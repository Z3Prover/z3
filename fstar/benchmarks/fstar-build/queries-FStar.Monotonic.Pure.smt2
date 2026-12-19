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

(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_pre () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.pure_wp_ (Universe Term) Term)
(declare-fun Prims.pure_wp_monotonic (Universe Term Term) Term)
(declare-fun Prims.pure_wp_monotonic0 (Universe Term Term) Term)
(declare-fun Prims.pure_wp_monotonic0@tok (Universe) Term)
(declare-fun Prims.pure_wp_monotonic@tok (Universe) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_82f1c66fc52d7ca50506371b76a76b12 (Universe Term Term Term) Term)
(declare-fun Tm_abs_96b7f337b3562ccffc2244a2cee24380 (Term Universe Term Term) Term)
(declare-fun Tm_abs_992d2912e47ada08416febbacbd69f7e (Universe Term Term) Term)
; q: pure_post a -> Prims.GTot prop
(declare-fun Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2 (Universe Term) Term)
; _: pure_post a -> pure_pre
(declare-fun Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6 (Universe Term) Term)
; a: Type -> wp: pure_wp' a -> prop
(declare-fun Tm_arrow_e0489a9f899b6efa6238a2ec0d1c85a2 (Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_2f3bca8c03ad80ab9e68d9dffe457885 (Universe Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; interpretation_Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,69-300,25); use=Prims.fst(300,9-300,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2 @u1 @x2))
     (and
      ;; def=Prims.fst(264,69-300,25); use=Prims.fst(300,9-300,26)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Prims.pure_post @u1 @x2)) (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid Prims_interpretation_Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2 @u1 @x2)))
    :qid Prims_interpretation_Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2))
  :named Prims_interpretation_Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2))
; interpretation_Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6
;;; Fact-ids: Name Prims.pure_wp'; Namespace Prims
(assert
 (! ;; def=Prims.fst(291,25-291,48); use=Prims.fst(291,25-291,48)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6 @u1 @x2))
     (and
      ;; def=Prims.fst(291,25-291,48); use=Prims.fst(291,25-291,48)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Prims.pure_post @u1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.pure_pre))
        :pattern ((ApplyTT @x0 @x3))
        :qid Prims_interpretation_Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6 @u1 @x2)))
    :qid Prims_interpretation_Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6))
  :named Prims_interpretation_Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6))
; interpretation_Tm_arrow_e0489a9f899b6efa6238a2ec0d1c85a2
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,78-299,46); use=Prims.fst(299,26-300,26)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e0489a9f899b6efa6238a2ec0d1c85a2 @u1))
     (and
      ;; def=Prims.fst(264,78-299,46); use=Prims.fst(299,26-300,26)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.pure_wp_ @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Prims_interpretation_Tm_arrow_e0489a9f899b6efa6238a2ec0d1c85a2.1))
      (IsTotFun @x0)
      ;; def=Prims.fst(264,78-299,46); use=Prims.fst(299,26-300,26)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Prims_interpretation_Tm_arrow_e0489a9f899b6efa6238a2ec0d1c85a2.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e0489a9f899b6efa6238a2ec0d1c85a2 @u1)))
    :qid Prims_interpretation_Tm_arrow_e0489a9f899b6efa6238a2ec0d1c85a2))
  :named Prims_interpretation_Tm_arrow_e0489a9f899b6efa6238a2ec0d1c85a2))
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
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for Prims.pure_wp_monotonic0
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(299,4-299,22); use=Prims.fst(299,4-299,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Prims.pure_wp_monotonic0 @u0 @x1 @x2)
     (Prims.l_Forall
      @u0
      (Prims.pure_post @u0 @x1)
      (Tm_abs_992d2912e47ada08416febbacbd69f7e @u0 @x1 @x2)))
    :pattern ((Prims.pure_wp_monotonic0 @u0 @x1 @x2))
    :qid defn_equation_Prims.pure_wp_monotonic0))
  :named defn_equation_Prims.pure_wp_monotonic0))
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
; Equation for Prims.pure_pre
;;; Fact-ids: Name Prims.pure_pre; Namespace Prims
(assert
 (! (= Prims.pure_pre Prims.prop) :named equation_Prims.pure_pre))
; Equation for Prims.pure_wp
;;; Fact-ids: Name Prims.pure_wp; Namespace Prims
(assert
 (! ;; def=Prims.fst(305,4-305,11); use=Prims.fst(305,4-305,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Prims.pure_wp @u0 @x1) (Tm_refine_2f3bca8c03ad80ab9e68d9dffe457885 @u0 @x1))
    :pattern ((Prims.pure_wp @u0 @x1))
    :qid equation_Prims.pure_wp))
  :named equation_Prims.pure_wp))
; Equation for Prims.pure_wp'
;;; Fact-ids: Name Prims.pure_wp'; Namespace Prims
(assert
 (! ;; def=Prims.fst(291,4-291,12); use=Prims.fst(291,4-291,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Prims.pure_wp_ @u0 @x1) (Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6 @u0 @x1))
    :pattern ((Prims.pure_wp_ @u0 @x1))
    :qid equation_Prims.pure_wp_))
  :named equation_Prims.pure_wp_))
; Equation for Prims.pure_wp_monotonic0
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(299,4-299,22); use=Prims.fst(299,4-299,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (Prims.pure_wp_monotonic0 @u0 @x1 @x2))
     ;; def=Prims.fst(300,2-300,75); use=Prims.fst(300,2-300,75)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x3 (Prims.pure_post @u0 @x1))
         (HasType @x4 (Prims.pure_post @u0 @x1))
         ;; def=Prims.fst(300,28-300,55); use=Prims.fst(300,28-300,55)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 @x1)
             ;; def=Prims.fst(300,43-300,46); use=Prims.fst(300,43-300,46)
             (Valid
              ;; def=Prims.fst(300,43-300,46); use=Prims.fst(300,43-300,46)
              (ApplyTT @x3 @x5)))
            ;; def=Prims.fst(300,51-300,54); use=Prims.fst(300,51-300,54)
            (Valid
             ;; def=Prims.fst(300,51-300,54); use=Prims.fst(300,51-300,54)
             (ApplyTT @x4 @x5)))
           :qid equation_Prims.pure_wp_monotonic0.2))
         ;; def=Prims.fst(300,61-300,65); use=Prims.fst(300,61-300,65)
         (Valid
          ;; def=Prims.fst(300,61-300,65); use=Prims.fst(300,61-300,65)
          (ApplyTT @x2 @x3)))
        ;; def=Prims.fst(300,70-300,74); use=Prims.fst(300,70-300,74)
        (Valid
         ;; def=Prims.fst(300,70-300,74); use=Prims.fst(300,70-300,74)
         (ApplyTT @x2 @x4)))
       :qid equation_Prims.pure_wp_monotonic0.1)))
    :pattern ((Prims.pure_wp_monotonic0 @u0 @x1 @x2))
    :qid equation_Prims.pure_wp_monotonic0))
  :named equation_Prims.pure_wp_monotonic0))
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
;;; Fact-ids: Name Prims.pure_pre; Namespace Prims
(assert
 (! (HasType Prims.pure_pre (Tm_type U_zero)) :named function_token_typing_Prims.pure_pre))
; function token typing
;;; Fact-ids: Name Prims.pure_wp_monotonic; Namespace Prims
(assert
 (! ;; def=Prims.fst(303,4-303,21); use=Prims.fst(303,4-303,21)
  (forall ((@u0 Universe))
   (! (HasType (Prims.pure_wp_monotonic@tok @u0) (Tm_arrow_e0489a9f899b6efa6238a2ec0d1c85a2 @u0))
    :pattern ((Prims.pure_wp_monotonic@tok @u0))
    :qid function_token_typing_Prims.pure_wp_monotonic))
  :named function_token_typing_Prims.pure_wp_monotonic))
; function token typing
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(299,4-299,22); use=Prims.fst(299,4-299,22)
  (forall ((@u0 Universe))
   (! (HasType (Prims.pure_wp_monotonic0@tok @u0) (Tm_arrow_e0489a9f899b6efa6238a2ec0d1c85a2 @u0))
    :pattern ((Prims.pure_wp_monotonic0@tok @u0))
    :qid function_token_typing_Prims.pure_wp_monotonic0))
  :named function_token_typing_Prims.pure_wp_monotonic0))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; haseq for Tm_refine_2f3bca8c03ad80ab9e68d9dffe457885
;;; Fact-ids: Name Prims.pure_wp; Namespace Prims
(assert
 (! ;; def=Prims.fst(305,24-305,61); use=Prims.fst(305,24-305,61)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_2f3bca8c03ad80ab9e68d9dffe457885 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.pure_wp_ @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_2f3bca8c03ad80ab9e68d9dffe457885 @u0 @x1))))
    :qid haseqTm_refine_2f3bca8c03ad80ab9e68d9dffe457885))
  :named haseqTm_refine_2f3bca8c03ad80ab9e68d9dffe457885))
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
; interpretation_Tm_abs_82f1c66fc52d7ca50506371b76a76b12
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(300,9-300,75); use=Prims.fst(300,9-300,75)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_82f1c66fc52d7ca50506371b76a76b12 @u1 @x2 @x3 @x4) @x0)
     (Prims.l_imp
      (Prims.l_Forall @u1 @x2 (Tm_abs_96b7f337b3562ccffc2244a2cee24380 @x2 @u1 @x3 @x0))
      (Prims.l_imp (ApplyTT @x4 @x3) (ApplyTT @x4 @x0))))
    :pattern ((ApplyTT (Tm_abs_82f1c66fc52d7ca50506371b76a76b12 @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_82f1c66fc52d7ca50506371b76a76b12))
  :named interpretation_Tm_abs_82f1c66fc52d7ca50506371b76a76b12))
; interpretation_Tm_abs_96b7f337b3562ccffc2244a2cee24380
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(300,28-300,55); use=Prims.fst(300,28-300,55)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_96b7f337b3562ccffc2244a2cee24380 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_imp (ApplyTT @x3 @x0) (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_96b7f337b3562ccffc2244a2cee24380 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_96b7f337b3562ccffc2244a2cee24380))
  :named interpretation_Tm_abs_96b7f337b3562ccffc2244a2cee24380))
; interpretation_Tm_abs_992d2912e47ada08416febbacbd69f7e
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(300,9-300,75); use=Prims.fst(300,9-300,75)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_992d2912e47ada08416febbacbd69f7e @u1 @x2 @x3) @x0)
     (Prims.l_Forall
      @u1
      (Prims.pure_post @u1 @x2)
      (Tm_abs_82f1c66fc52d7ca50506371b76a76b12 @u1 @x2 @x0 @x3)))
    :pattern ((ApplyTT (Tm_abs_992d2912e47ada08416febbacbd69f7e @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_992d2912e47ada08416febbacbd69f7e))
  :named interpretation_Tm_abs_992d2912e47ada08416febbacbd69f7e))
; kinding_Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,69-300,25); use=Prims.fst(300,9-300,26)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2))
  :named kinding_Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2))
; kinding_Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6
;;; Fact-ids: Name Prims.pure_wp'; Namespace Prims
(assert
 (! ;; def=Prims.fst(291,25-291,48); use=Prims.fst(291,25-291,48)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6))
  :named kinding_Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6))
; kinding_Tm_arrow_e0489a9f899b6efa6238a2ec0d1c85a2
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,78-299,46); use=Prims.fst(299,26-300,26)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_e0489a9f899b6efa6238a2ec0d1c85a2 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_e0489a9f899b6efa6238a2ec0d1c85a2 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_e0489a9f899b6efa6238a2ec0d1c85a2))
  :named kinding_Tm_arrow_e0489a9f899b6efa6238a2ec0d1c85a2))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(300,2-300,75); use=Prims.fst(300,2-300,75)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       @u0
       (Prims.pure_post @u0 @x1)
       (Tm_abs_992d2912e47ada08416febbacbd69f7e @u0 @x1 @x2)))
     ;; def=Prims.fst(300,2-300,75); use=Prims.fst(300,2-300,75)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x3 (Prims.pure_post @u0 @x1))
         (HasType @x4 (Prims.pure_post @u0 @x1))
         ;; def=Prims.fst(300,28-300,55); use=Prims.fst(300,28-300,55)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 @x1)
             ;; def=Prims.fst(300,43-300,46); use=Prims.fst(300,43-300,46)
             (Valid
              ;; def=Prims.fst(300,43-300,46); use=Prims.fst(300,43-300,46)
              (ApplyTT @x3 @x5)))
            ;; def=Prims.fst(300,51-300,54); use=Prims.fst(300,51-300,54)
            (Valid
             ;; def=Prims.fst(300,51-300,54); use=Prims.fst(300,51-300,54)
             (ApplyTT @x4 @x5)))
           :qid l_quant_interp_4e4c3c0f091568c0ddff9ec82ab9b7b6.2))
         ;; def=Prims.fst(300,61-300,65); use=Prims.fst(300,61-300,65)
         (Valid
          ;; def=Prims.fst(300,61-300,65); use=Prims.fst(300,61-300,65)
          (ApplyTT @x2 @x3)))
        ;; def=Prims.fst(300,70-300,74); use=Prims.fst(300,70-300,74)
        (Valid
         ;; def=Prims.fst(300,70-300,74); use=Prims.fst(300,70-300,74)
         (ApplyTT @x2 @x4)))
       :qid l_quant_interp_4e4c3c0f091568c0ddff9ec82ab9b7b6.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        @u0
        (Prims.pure_post @u0 @x1)
        (Tm_abs_992d2912e47ada08416febbacbd69f7e @u0 @x1 @x2))))
    :qid l_quant_interp_4e4c3c0f091568c0ddff9ec82ab9b7b6))
  :named l_quant_interp_4e4c3c0f091568c0ddff9ec82ab9b7b6))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(300,28-300,55); use=Prims.fst(300,28-300,55)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_96b7f337b3562ccffc2244a2cee24380 @x1 @u0 @x2 @x3)))
     ;; def=Prims.fst(300,28-300,55); use=Prims.fst(300,28-300,55)
     (forall ((@x4 Term))
      (! (implies
        (and
         (HasType @x4 @x1)
         ;; def=Prims.fst(300,43-300,46); use=Prims.fst(300,43-300,46)
         (Valid
          ;; def=Prims.fst(300,43-300,46); use=Prims.fst(300,43-300,46)
          (ApplyTT @x2 @x4)))
        ;; def=Prims.fst(300,51-300,54); use=Prims.fst(300,51-300,54)
        (Valid
         ;; def=Prims.fst(300,51-300,54); use=Prims.fst(300,51-300,54)
         (ApplyTT @x3 @x4)))
       :qid l_quant_interp_7619c62a8938877829d67e105734fb38.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_96b7f337b3562ccffc2244a2cee24380 @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_7619c62a8938877829d67e105734fb38))
  :named l_quant_interp_7619c62a8938877829d67e105734fb38))
; refinement_interpretation
;;; Fact-ids: Name Prims.pure_wp; Namespace Prims
(assert
 (! ;; def=Prims.fst(305,24-305,61); use=Prims.fst(305,24-305,61)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2f3bca8c03ad80ab9e68d9dffe457885 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.pure_wp_ @u2 @x3))
      ;; def=Prims.fst(305,38-305,60); use=Prims.fst(305,38-305,60)
      (Valid
       ;; def=Prims.fst(305,38-305,60); use=Prims.fst(305,38-305,60)
       (Prims.pure_wp_monotonic @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2f3bca8c03ad80ab9e68d9dffe457885 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_2f3bca8c03ad80ab9e68d9dffe457885))
  :named refinement_interpretation_Tm_refine_2f3bca8c03ad80ab9e68d9dffe457885))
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
; refinement kinding
;;; Fact-ids: Name Prims.pure_wp; Namespace Prims
(assert
 (! ;; def=Prims.fst(305,24-305,61); use=Prims.fst(305,24-305,61)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_2f3bca8c03ad80ab9e68d9dffe457885 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_2f3bca8c03ad80ab9e68d9dffe457885 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_2f3bca8c03ad80ab9e68d9dffe457885))
  :named refinement_kinding_Tm_refine_2f3bca8c03ad80ab9e68d9dffe457885))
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
; Name-token correspondence
;;; Fact-ids: Name Prims.pure_wp_monotonic; Namespace Prims
(assert
 (! ;; def=Prims.fst(303,4-303,21); use=Prims.fst(303,4-303,21)
  (forall ((@u0 Universe))
   (! ;; def=Prims.fst(303,4-303,21); use=Prims.fst(303,4-303,21)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (Prims.pure_wp_monotonic@tok @u0) @x1) @x2)
       (Prims.pure_wp_monotonic @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (Prims.pure_wp_monotonic@tok @u0) @x1) @x2))
      :pattern ((Prims.pure_wp_monotonic @u0 @x1 @x2))
      :qid token_correspondence_Prims.pure_wp_monotonic.1))
    :pattern ((Prims.pure_wp_monotonic@tok @u0))
    :qid token_correspondence_Prims.pure_wp_monotonic))
  :named token_correspondence_Prims.pure_wp_monotonic))
; Name-token correspondence
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(299,4-299,22); use=Prims.fst(299,4-299,22)
  (forall ((@u0 Universe))
   (! ;; def=Prims.fst(299,4-299,22); use=Prims.fst(299,4-299,22)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (Prims.pure_wp_monotonic0@tok @u0) @x1) @x2)
       (Prims.pure_wp_monotonic0 @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (Prims.pure_wp_monotonic0@tok @u0) @x1) @x2))
      :pattern ((Prims.pure_wp_monotonic0 @u0 @x1 @x2))
      :qid token_correspondence_Prims.pure_wp_monotonic0.1))
    :pattern ((Prims.pure_wp_monotonic0@tok @u0))
    :qid token_correspondence_Prims.pure_wp_monotonic0))
  :named token_correspondence_Prims.pure_wp_monotonic0))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,11-264,19); use=Prims.fst(264,11-264,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0)))
     (HasType (Prims.l_Forall @u0 @x1 @x2) Prims.prop))
    :pattern ((Prims.l_Forall @u0 @x1 @x2))
    :qid typing_Prims.l_Forall))
  :named typing_Prims.l_Forall))
; free var typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
;;; Fact-ids: Name Prims.pure_pre; Namespace Prims
(assert
 (! (HasType Prims.pure_pre (Tm_type U_zero)) :named typing_Prims.pure_pre))
; free var typing
;;; Fact-ids: Name Prims.pure_wp; Namespace Prims
(assert
 (! ;; def=Prims.fst(305,4-305,11); use=Prims.fst(305,4-305,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (Prims.pure_wp @u0 @x1) (Tm_type @u0)))
    :pattern ((Prims.pure_wp @u0 @x1))
    :qid typing_Prims.pure_wp))
  :named typing_Prims.pure_wp))
; free var typing
;;; Fact-ids: Name Prims.pure_wp'; Namespace Prims
(assert
 (! ;; def=Prims.fst(291,4-291,12); use=Prims.fst(291,4-291,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (Prims.pure_wp_ @u0 @x1) (Tm_type @u0)))
    :pattern ((Prims.pure_wp_ @u0 @x1))
    :qid typing_Prims.pure_wp_))
  :named typing_Prims.pure_wp_))
; free var typing
;;; Fact-ids: Name Prims.pure_wp_monotonic; Namespace Prims
(assert
 (! ;; def=Prims.fst(303,4-303,21); use=Prims.fst(303,4-303,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.pure_wp_ @u0 @x1)))
     (HasType (Prims.pure_wp_monotonic @u0 @x1 @x2) Prims.prop))
    :pattern ((Prims.pure_wp_monotonic @u0 @x1 @x2))
    :qid typing_Prims.pure_wp_monotonic))
  :named typing_Prims.pure_wp_monotonic))
; free var typing
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(299,4-299,22); use=Prims.fst(299,4-299,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.pure_wp_ @u0 @x1)))
     (HasType (Prims.pure_wp_monotonic0 @u0 @x1 @x2) Prims.prop))
    :pattern ((Prims.pure_wp_monotonic0 @u0 @x1 @x2))
    :qid typing_Prims.pure_wp_monotonic0))
  :named typing_Prims.pure_wp_monotonic0))
; free var typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; typing_Tm_abs_82f1c66fc52d7ca50506371b76a76b12
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(300,9-300,75); use=Prims.fst(300,9-300,75)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_82f1c66fc52d7ca50506371b76a76b12 @u0 @x1 @x2 @x3)
     (Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2 @u0 @x1))
    :pattern ((Tm_abs_82f1c66fc52d7ca50506371b76a76b12 @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_82f1c66fc52d7ca50506371b76a76b12))
  :named typing_Tm_abs_82f1c66fc52d7ca50506371b76a76b12))
; typing_Tm_abs_96b7f337b3562ccffc2244a2cee24380
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(300,28-300,55); use=Prims.fst(300,28-300,55)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_96b7f337b3562ccffc2244a2cee24380 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_96b7f337b3562ccffc2244a2cee24380 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_96b7f337b3562ccffc2244a2cee24380))
  :named typing_Tm_abs_96b7f337b3562ccffc2244a2cee24380))
; typing_Tm_abs_992d2912e47ada08416febbacbd69f7e
;;; Fact-ids: Name Prims.pure_wp_monotonic0; Namespace Prims
(assert
 (! ;; def=Prims.fst(300,9-300,75); use=Prims.fst(300,9-300,75)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_992d2912e47ada08416febbacbd69f7e @u0 @x1 @x2)
     (Tm_arrow_06b7d8f2bbc1c825f638f46503c551f2 @u0 @x1))
    :pattern ((Tm_abs_992d2912e47ada08416febbacbd69f7e @u0 @x1 @x2))
    :qid typing_Tm_abs_992d2912e47ada08416febbacbd69f7e))
  :named typing_Tm_abs_992d2912e47ada08416febbacbd69f7e))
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
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Prims.pure_wp_monotonic0 @u0 @x1 @x2)
     (ApplyTT (ApplyTT (Prims.pure_wp_monotonic0@tok @u0) @x1) @x2))
    :pattern ((Prims.pure_wp_monotonic0 @u0 @x1 @x2))
    :qid @kick_partial_app_bfb8c4bfbb8417cd57568001b8a8840d))
  :named @kick_partial_app_bfb8c4bfbb8417cd57568001b8a8840d))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Prims.pure_wp_monotonic @u0 @x1 @x2)
     (ApplyTT (ApplyTT (Prims.pure_wp_monotonic@tok @u0) @x1) @x2))
    :pattern ((Prims.pure_wp_monotonic @u0 @x1 @x2))
    :qid @kick_partial_app_e07028b74e8125807c17280b8e78afb9))
  :named @kick_partial_app_e07028b74e8125807c17280b8e78afb9))
; Encoding query formula : forall (a: Type) (wp: Prims.pure_wp a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (forall (p: Prims.pure_post a) (q: Prims.pure_post a).
;             (forall (x: a). p x ==> q x) ==> wp p ==> wp q) ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         Prims.pure_wp_monotonic0 == Prims.pure_wp_monotonic ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let elim_pure_wp_monotonicity’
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
      (and (HasType @x0 (Tm_type a)) (HasType @x1 (Prims.pure_wp a @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Monotonic.Pure.fst(38,4-38,63)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Monotonic.Pure.fst(34,2-34,75); use=FStar.Monotonic.Pure.fst(37,11-37,30)
              (forall ((@x4 Term) (@x5 Term))
               (! (implies
                 (and
                  (HasType @x4 (Prims.pure_post a @x0))
                  (HasType @x5 (Prims.pure_post a @x0))
                  ;; def=FStar.Monotonic.Pure.fst(34,28-34,55); use=FStar.Monotonic.Pure.fst(37,11-37,30)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 @x0)
                      ;; def=FStar.Monotonic.Pure.fst(34,43-34,46); use=FStar.Monotonic.Pure.fst(37,11-37,30)
                      (Valid
                       ;; def=FStar.Monotonic.Pure.fst(34,43-34,46); use=FStar.Monotonic.Pure.fst(37,11-37,30)
                       (ApplyTT @x4 @x6)))
                     ;; def=FStar.Monotonic.Pure.fst(34,51-34,54); use=FStar.Monotonic.Pure.fst(37,11-37,30)
                     (Valid
                      ;; def=FStar.Monotonic.Pure.fst(34,51-34,54); use=FStar.Monotonic.Pure.fst(37,11-37,30)
                      (ApplyTT @x5 @x6)))
                    :qid @query.4))
                  ;; def=FStar.Monotonic.Pure.fst(34,61-34,65); use=FStar.Monotonic.Pure.fst(37,11-37,30)
                  (Valid
                   ;; def=FStar.Monotonic.Pure.fst(34,61-34,65); use=FStar.Monotonic.Pure.fst(37,11-37,30)
                   (ApplyTT @x1 @x4)))
                 ;; def=FStar.Monotonic.Pure.fst(34,70-34,74); use=FStar.Monotonic.Pure.fst(37,11-37,30)
                 (or
                  label_2
                  ;; def=FStar.Monotonic.Pure.fst(34,70-34,74); use=FStar.Monotonic.Pure.fst(37,11-37,30)
                  (Valid
                   ;; def=FStar.Monotonic.Pure.fst(34,70-34,74); use=FStar.Monotonic.Pure.fst(37,11-37,30)
                   (ApplyTT @x1 @x5))))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Monotonic.Pure.fst(38,4-38,63)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Monotonic.Pure.fst(38,4-38,63)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Monotonic.Pure.fst(38,4-38,63)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Monotonic.Pure.fst(38,4-38,63)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Monotonic.Pure.fst(38,4-38,63)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Monotonic.Pure.fst(38,4-38,17)
             (= (Prims.pure_wp_monotonic0@tok a) (Prims.pure_wp_monotonic@tok a)))
            ;; def=Prims.fst(409,83-409,96); use=FStar.Monotonic.Pure.fst(38,4-38,63)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Monotonic.Pure.fst(38,4-38,63)
             (ApplyTT @x2 @x3)))
           :qid @query.5)))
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

; QUERY ID: (FStar.Monotonic.Pure.elim_pure_wp_monotonicity, 1)
; STATUS: unsat
