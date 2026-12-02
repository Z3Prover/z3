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

(declare-fun FStar.ReflexiveTransitiveClosure.binrel (Universe Term) Term)
(declare-fun FStar.ReflexiveTransitiveClosure.closure (Universe Term Term) Term)
(declare-fun FStar.ReflexiveTransitiveClosure.closure@tok (Universe) Term)
(declare-fun FStar.ReflexiveTransitiveClosure.preorder (Universe Term) Term)
(declare-fun FStar.ReflexiveTransitiveClosure.preorder_rel (Universe Term Term) Term)
(declare-fun FStar.ReflexiveTransitiveClosure.reflexive (Universe Term Term) Term)
(declare-fun FStar.ReflexiveTransitiveClosure.transitive (Universe Term Term) Term)
(declare-fun FStar.WellFounded.binrel (Universe Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_2731b09397256d9a47374d9f82e2d034 (Term Universe Term) Term)
(declare-fun Tm_abs_cafb707b7f037edb87efddab40dde2b8 (Term Universe Term) Term)
(declare-fun Tm_abs_dee702e12f23a86ceb02d2057cb9c94e (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_e0f4762bfbd4803896d91b951f187426 (Term Universe Term Term) Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; r: binrel a -> preorder a
(declare-fun Tm_arrow_fb0e5ff8423a52b689b671c7323179a3 (Universe) Term)
(declare-fun Tm_refine_0c9cc7066f159da9f2304f36bc009670 (Universe Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 (Universe Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_step; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
    :qid @kick_partial_app_a066686a500914fa91a34b63eba3c228))
  :named @kick_partial_app_a066686a500914fa91a34b63eba3c228))
; kick_partial_app
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.induct; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
    :qid @kick_partial_app_c3e901df4713c2129f91bb8b0035dddb))
  :named @kick_partial_app_c3e901df4713c2129f91bb8b0035dddb))
; interpretation_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(51,16-51,59); use=FStar.ReflexiveTransitiveClosure.fsti(51,16-51,59)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fb0e5ff8423a52b689b671c7323179a3 @u1))
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(51,16-51,59); use=FStar.ReflexiveTransitiveClosure.fsti(51,16-51,59)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.ReflexiveTransitiveClosure.binrel @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (FStar.ReflexiveTransitiveClosure.preorder @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3.1))
      (IsTotFun @x0)
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(51,16-51,59); use=FStar.ReflexiveTransitiveClosure.fsti(51,16-51,59)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fb0e5ff8423a52b689b671c7323179a3 @u1)))
    :qid FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3))
  :named FStar.ReflexiveTransitiveClosure_interpretation_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3))
; interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.WellFounded.binrel; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(27,12-27,36); use=FStar.WellFounded.fst(27,22-27,36)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2))
     (and
      ;; def=FStar.WellFounded.fst(27,12-27,36); use=FStar.WellFounded.fst(27,22-27,36)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.WellFounded_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(27,12-27,36); use=FStar.WellFounded.fst(27,22-27,36)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.WellFounded_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named FStar.WellFounded_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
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
; Equation for FStar.ReflexiveTransitiveClosure.preorder_rel
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder_rel; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(43,4-43,16); use=FStar.ReflexiveTransitiveClosure.fsti(43,4-43,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.preorder_rel @u0 @x1 @x2)
     (Prims.l_and
      (FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2)
      (FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2)))
    :pattern ((FStar.ReflexiveTransitiveClosure.preorder_rel @u0 @x1 @x2))
    :qid defn_equation_FStar.ReflexiveTransitiveClosure.preorder_rel))
  :named defn_equation_FStar.ReflexiveTransitiveClosure.preorder_rel))
; Equation for FStar.ReflexiveTransitiveClosure.reflexive
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.reflexive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(37,4-37,13); use=FStar.ReflexiveTransitiveClosure.fsti(37,4-37,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2)))
    :pattern ((FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2))
    :qid defn_equation_FStar.ReflexiveTransitiveClosure.reflexive))
  :named defn_equation_FStar.ReflexiveTransitiveClosure.reflexive))
; Equation for FStar.ReflexiveTransitiveClosure.transitive
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(40,4-40,14); use=FStar.ReflexiveTransitiveClosure.fsti(40,4-40,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u0 @x2)))
    :pattern ((FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2))
    :qid defn_equation_FStar.ReflexiveTransitiveClosure.transitive))
  :named defn_equation_FStar.ReflexiveTransitiveClosure.transitive))
; Equation for FStar.ReflexiveTransitiveClosure.binrel
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.binrel; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(33,4-33,10); use=FStar.ReflexiveTransitiveClosure.fsti(33,4-33,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1)
     (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
    :pattern ((FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))
    :qid equation_FStar.ReflexiveTransitiveClosure.binrel))
  :named equation_FStar.ReflexiveTransitiveClosure.binrel))
; Equation for FStar.ReflexiveTransitiveClosure.preorder
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,5-46,13); use=FStar.ReflexiveTransitiveClosure.fsti(46,5-46,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.preorder @u0 @x1)
     (Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 @u0 @x1))
    :pattern ((FStar.ReflexiveTransitiveClosure.preorder @u0 @x1))
    :qid equation_FStar.ReflexiveTransitiveClosure.preorder))
  :named equation_FStar.ReflexiveTransitiveClosure.preorder))
; Equation for FStar.ReflexiveTransitiveClosure.preorder_rel
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder_rel; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(43,4-43,16); use=FStar.ReflexiveTransitiveClosure.fsti(43,4-43,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.ReflexiveTransitiveClosure.preorder_rel @u0 @x1 @x2))
     ;; def=FStar.ReflexiveTransitiveClosure.fsti(44,2-44,33); use=FStar.ReflexiveTransitiveClosure.fsti(44,2-44,33)
     (and
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(44,2-44,15); use=FStar.ReflexiveTransitiveClosure.fsti(44,2-44,15)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fsti(44,2-44,15); use=FStar.ReflexiveTransitiveClosure.fsti(44,2-44,15)
       (FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2))
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(44,19-44,33); use=FStar.ReflexiveTransitiveClosure.fsti(44,19-44,33)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fsti(44,19-44,33); use=FStar.ReflexiveTransitiveClosure.fsti(44,19-44,33)
       (FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2))))
    :pattern ((FStar.ReflexiveTransitiveClosure.preorder_rel @u0 @x1 @x2))
    :qid equation_FStar.ReflexiveTransitiveClosure.preorder_rel))
  :named equation_FStar.ReflexiveTransitiveClosure.preorder_rel))
; Equation for FStar.ReflexiveTransitiveClosure.reflexive
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.reflexive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(37,4-37,13); use=FStar.ReflexiveTransitiveClosure.fsti(37,4-37,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2))
     ;; def=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23); use=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.ReflexiveTransitiveClosure.fsti(38,16-38,23); use=FStar.ReflexiveTransitiveClosure.fsti(38,16-38,23)
        (Valid
         ;; def=FStar.ReflexiveTransitiveClosure.fsti(38,16-38,23); use=FStar.ReflexiveTransitiveClosure.fsti(38,16-38,23)
         (ApplyTT (ApplyTT @x2 @x3) @x3)))
       :qid equation_FStar.ReflexiveTransitiveClosure.reflexive.1)))
    :pattern ((FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2))
    :qid equation_FStar.ReflexiveTransitiveClosure.reflexive))
  :named equation_FStar.ReflexiveTransitiveClosure.reflexive))
; Equation for FStar.ReflexiveTransitiveClosure.transitive
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(40,4-40,14); use=FStar.ReflexiveTransitiveClosure.fsti(40,4-40,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2))
     ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,2-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,2-41,60)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x3 @x1)
         (HasType @x4 @x1)
         (HasType @x5 @x1)
         ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,29-41,36); use=FStar.ReflexiveTransitiveClosure.fsti(41,29-41,36)
         (Valid
          ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,29-41,36); use=FStar.ReflexiveTransitiveClosure.fsti(41,29-41,36)
          (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,40-41,47); use=FStar.ReflexiveTransitiveClosure.fsti(41,40-41,47)
         (Valid
          ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,40-41,47); use=FStar.ReflexiveTransitiveClosure.fsti(41,40-41,47)
          (ApplyTT (ApplyTT @x2 @x4) @x5)))
        ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,53-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,53-41,60)
        (Valid
         ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,53-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,53-41,60)
         (ApplyTT (ApplyTT @x2 @x3) @x5)))
       :qid equation_FStar.ReflexiveTransitiveClosure.transitive.1)))
    :pattern ((FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2))
    :qid equation_FStar.ReflexiveTransitiveClosure.transitive))
  :named equation_FStar.ReflexiveTransitiveClosure.transitive))
; Equation for FStar.WellFounded.binrel
;;; Fact-ids: Name FStar.WellFounded.binrel; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(27,4-27,10); use=FStar.WellFounded.fst(27,4-27,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.WellFounded.binrel @u0 @x1) (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
    :pattern ((FStar.WellFounded.binrel @u0 @x1))
    :qid equation_FStar.WellFounded.binrel))
  :named equation_FStar.WellFounded.binrel))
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
; function token typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(51,4-51,11); use=FStar.ReflexiveTransitiveClosure.fsti(51,4-51,11)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.ReflexiveTransitiveClosure.closure@tok @u0)
     (Tm_arrow_fb0e5ff8423a52b689b671c7323179a3 @u0))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure@tok @u0))
    :qid function_token_typing_FStar.ReflexiveTransitiveClosure.closure))
  :named function_token_typing_FStar.ReflexiveTransitiveClosure.closure))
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
; haseq for Tm_refine_0c9cc7066f159da9f2304f36bc009670
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_step; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(54,58-54,71); use=FStar.ReflexiveTransitiveClosure.fsti(54,58-54,71)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x3)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named haseqTm_refine_0c9cc7066f159da9f2304f36bc009670))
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
; haseq for Tm_refine_e2000d527e85ef172327a7b41ca3dfb5
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,40-46,74); use=FStar.ReflexiveTransitiveClosure.fsti(46,40-46,74)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 @u0 @x1))))
    :qid haseqTm_refine_e2000d527e85ef172327a7b41ca3dfb5))
  :named haseqTm_refine_e2000d527e85ef172327a7b41ca3dfb5))
; interpretation_Tm_abs_2731b09397256d9a47374d9f82e2d034
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.reflexive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23); use=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u2 @x3) @x0)
     (ApplyTT (ApplyTT @x3 @x0) @x0))
    :pattern ((ApplyTT (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_2731b09397256d9a47374d9f82e2d034))
  :named interpretation_Tm_abs_2731b09397256d9a47374d9f82e2d034))
; interpretation_Tm_abs_cafb707b7f037edb87efddab40dde2b8
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,15-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,15-41,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
  :named interpretation_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
; interpretation_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,21-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,21-41,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_imp
      (Prims.l_and (ApplyTT (ApplyTT @x3 @x4) @x5) (ApplyTT (ApplyTT @x3 @x5) @x0))
      (ApplyTT (ApplyTT @x3 @x4) @x0)))
    :pattern ((ApplyTT (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
  :named interpretation_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
; interpretation_Tm_abs_e0f4762bfbd4803896d91b951f187426
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,21-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,21-41,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x1 @u2 @x3 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_e0f4762bfbd4803896d91b951f187426))
  :named interpretation_Tm_abs_e0f4762bfbd4803896d91b951f187426))
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.WellFounded.binrel; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(27,12-27,36); use=FStar.WellFounded.fst(27,22-27,36)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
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
; kinding_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(51,16-51,59); use=FStar.ReflexiveTransitiveClosure.fsti(51,16-51,59)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_fb0e5ff8423a52b689b671c7323179a3 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_fb0e5ff8423a52b689b671c7323179a3 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3))
  :named kinding_Tm_arrow_fb0e5ff8423a52b689b671c7323179a3))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,2-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,2-41,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u0 @x2)))
     ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,2-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,2-41,60)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x3 @x1)
         (HasType @x4 @x1)
         (HasType @x5 @x1)
         ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,29-41,36); use=FStar.ReflexiveTransitiveClosure.fsti(41,29-41,36)
         (Valid
          ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,29-41,36); use=FStar.ReflexiveTransitiveClosure.fsti(41,29-41,36)
          (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,40-41,47); use=FStar.ReflexiveTransitiveClosure.fsti(41,40-41,47)
         (Valid
          ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,40-41,47); use=FStar.ReflexiveTransitiveClosure.fsti(41,40-41,47)
          (ApplyTT (ApplyTT @x2 @x4) @x5)))
        ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,53-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,53-41,60)
        (Valid
         ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,53-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,53-41,60)
         (ApplyTT (ApplyTT @x2 @x3) @x5)))
       :qid l_quant_interp_024cbaf4b1d0dae752d50a3c76fdca93.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u0 @x2))))
    :qid l_quant_interp_024cbaf4b1d0dae752d50a3c76fdca93))
  :named l_quant_interp_024cbaf4b1d0dae752d50a3c76fdca93))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.reflexive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23); use=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2)))
     ;; def=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23); use=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.ReflexiveTransitiveClosure.fsti(38,16-38,23); use=FStar.ReflexiveTransitiveClosure.fsti(38,16-38,23)
        (Valid
         ;; def=FStar.ReflexiveTransitiveClosure.fsti(38,16-38,23); use=FStar.ReflexiveTransitiveClosure.fsti(38,16-38,23)
         (ApplyTT (ApplyTT @x2 @x3) @x3)))
       :qid l_quant_interp_41b55f66936a3669e84b87fac0d30a92.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2))))
    :qid l_quant_interp_41b55f66936a3669e84b87fac0d30a92))
  :named l_quant_interp_41b55f66936a3669e84b87fac0d30a92))
; Lemma: FStar.ReflexiveTransitiveClosure.closure_step
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_step; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x2 @x3 @x1)))
     ;; def=FStar.ReflexiveTransitiveClosure.fsti(55,20-55,33); use=FStar.ReflexiveTransitiveClosure.fsti(55,20-55,33)
     (Valid
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(55,20-55,33); use=FStar.ReflexiveTransitiveClosure.fsti(55,20-55,33)
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2) @x3)
       @x4)))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2) @x3)
       @x4))
    :qid lemma_FStar.ReflexiveTransitiveClosure.closure_step))
  :named lemma_FStar.ReflexiveTransitiveClosure.closure_step))
; refinement_interpretation
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_step; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(54,58-54,71); use=FStar.ReflexiveTransitiveClosure.fsti(54,58-54,71)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x5)
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(54,64-54,69); use=FStar.ReflexiveTransitiveClosure.fsti(54,64-54,69)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fsti(54,64-54,69); use=FStar.ReflexiveTransitiveClosure.fsti(54,64-54,69)
       (ApplyTT (ApplyTT @x3 @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named refinement_interpretation_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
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
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,40-46,74); use=FStar.ReflexiveTransitiveClosure.fsti(46,40-46,74)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.ReflexiveTransitiveClosure.binrel @u2 @x3))
      ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,57-46,73); use=FStar.ReflexiveTransitiveClosure.fsti(46,57-46,73)
      (Valid
       ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,57-46,73); use=FStar.ReflexiveTransitiveClosure.fsti(46,57-46,73)
       (FStar.ReflexiveTransitiveClosure.preorder_rel @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_e2000d527e85ef172327a7b41ca3dfb5))
  :named refinement_interpretation_Tm_refine_e2000d527e85ef172327a7b41ca3dfb5))
; refinement kinding
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure_step; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(54,58-54,71); use=FStar.ReflexiveTransitiveClosure.fsti(54,58-54,71)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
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
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,40-46,74); use=FStar.ReflexiveTransitiveClosure.fsti(46,40-46,74)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e2000d527e85ef172327a7b41ca3dfb5 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e2000d527e85ef172327a7b41ca3dfb5))
  :named refinement_kinding_Tm_refine_e2000d527e85ef172327a7b41ca3dfb5))
; Name-token correspondence
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(51,4-51,11); use=FStar.ReflexiveTransitiveClosure.fsti(51,4-51,11)
  (forall ((@u0 Universe))
   (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(51,4-51,11); use=FStar.ReflexiveTransitiveClosure.fsti(51,4-51,11)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2)
       (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2))
      :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
      :qid token_correspondence_FStar.ReflexiveTransitiveClosure.closure.1))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure@tok @u0))
    :qid token_correspondence_FStar.ReflexiveTransitiveClosure.closure))
  :named token_correspondence_FStar.ReflexiveTransitiveClosure.closure))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.binrel; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(33,4-33,10); use=FStar.ReflexiveTransitiveClosure.fsti(33,4-33,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.ReflexiveTransitiveClosure.binrel @u0 @x1))
    :qid typing_FStar.ReflexiveTransitiveClosure.binrel))
  :named typing_FStar.ReflexiveTransitiveClosure.binrel))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.closure; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(51,4-51,11); use=FStar.ReflexiveTransitiveClosure.fsti(51,4-51,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1)))
     (HasType
      (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2)
      (FStar.ReflexiveTransitiveClosure.preorder @u0 @x1)))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
    :qid typing_FStar.ReflexiveTransitiveClosure.closure))
  :named typing_FStar.ReflexiveTransitiveClosure.closure))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(46,5-46,13); use=FStar.ReflexiveTransitiveClosure.fsti(46,5-46,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.ReflexiveTransitiveClosure.preorder @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.ReflexiveTransitiveClosure.preorder @u0 @x1))
    :qid typing_FStar.ReflexiveTransitiveClosure.preorder))
  :named typing_FStar.ReflexiveTransitiveClosure.preorder))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.preorder_rel; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(43,4-43,16); use=FStar.ReflexiveTransitiveClosure.fsti(43,4-43,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1)))
     (HasType (FStar.ReflexiveTransitiveClosure.preorder_rel @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.ReflexiveTransitiveClosure.preorder_rel @u0 @x1 @x2))
    :qid typing_FStar.ReflexiveTransitiveClosure.preorder_rel))
  :named typing_FStar.ReflexiveTransitiveClosure.preorder_rel))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.reflexive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(37,4-37,13); use=FStar.ReflexiveTransitiveClosure.fsti(37,4-37,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1)))
     (HasType (FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.ReflexiveTransitiveClosure.reflexive @u0 @x1 @x2))
    :qid typing_FStar.ReflexiveTransitiveClosure.reflexive))
  :named typing_FStar.ReflexiveTransitiveClosure.reflexive))
; free var typing
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(40,4-40,14); use=FStar.ReflexiveTransitiveClosure.fsti(40,4-40,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.ReflexiveTransitiveClosure.binrel @u0 @x1)))
     (HasType (FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.ReflexiveTransitiveClosure.transitive @u0 @x1 @x2))
    :qid typing_FStar.ReflexiveTransitiveClosure.transitive))
  :named typing_FStar.ReflexiveTransitiveClosure.transitive))
; free var typing
;;; Fact-ids: Name FStar.WellFounded.binrel; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(27,4-27,10); use=FStar.WellFounded.fst(27,4-27,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.WellFounded.binrel @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.WellFounded.binrel @u0 @x1))
    :qid typing_FStar.WellFounded.binrel))
  :named typing_FStar.WellFounded.binrel))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; typing_Tm_abs_2731b09397256d9a47374d9f82e2d034
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.reflexive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23); use=FStar.ReflexiveTransitiveClosure.fsti(38,2-38,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_2731b09397256d9a47374d9f82e2d034 @x0 @u1 @x2))
    :qid typing_Tm_abs_2731b09397256d9a47374d9f82e2d034))
  :named typing_Tm_abs_2731b09397256d9a47374d9f82e2d034))
; typing_Tm_abs_cafb707b7f037edb87efddab40dde2b8
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,15-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,15-41,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x0 @u1 @x2))
    :qid typing_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
  :named typing_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
; typing_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,21-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,21-41,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
  :named typing_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
; typing_Tm_abs_e0f4762bfbd4803896d91b951f187426
;;; Fact-ids: Name FStar.ReflexiveTransitiveClosure.transitive; Namespace FStar.ReflexiveTransitiveClosure
(assert
 (! ;; def=FStar.ReflexiveTransitiveClosure.fsti(41,21-41,60); use=FStar.ReflexiveTransitiveClosure.fsti(41,21-41,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_e0f4762bfbd4803896d91b951f187426 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_e0f4762bfbd4803896d91b951f187426))
  :named typing_Tm_abs_e0f4762bfbd4803896d91b951f187426))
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
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (a: Type) (r_a: FStar.WellFounded.binrel a) (x: a) (y: a) (z: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.ReflexiveTransitiveClosure.closure r_a x y /\ r_a y z /\
;     (forall (pure_result: Prims.unit).
;         FStar.ReflexiveTransitiveClosure.closure r_a x z ==> p pure_result) ==>
;     FStar.ReflexiveTransitiveClosure.closure r_a y z /\
;     (forall (pure_result: Prims.unit).
;         FStar.ReflexiveTransitiveClosure.closure r_a y z ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let closure_transitive’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.WellFounded.binrel a @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.LexicographicOrdering.fst(28,16-28,31); use=FStar.LexicographicOrdering.fst(33,4-33,28)
          (Valid
           ;; def=FStar.LexicographicOrdering.fst(28,16-28,31); use=FStar.LexicographicOrdering.fst(33,4-33,28)
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok a) @x0) @x1)
             @x2)
            @x3))
          ;; def=FStar.LexicographicOrdering.fst(29,16-29,23); use=FStar.LexicographicOrdering.fst(33,4-33,28)
          (Valid
           ;; def=FStar.LexicographicOrdering.fst(29,16-29,23); use=FStar.LexicographicOrdering.fst(33,4-33,28)
           (ApplyTT (ApplyTT @x1 @x3) @x4))
          ;; def=Prims.fst(409,36-409,97); use=FStar.LexicographicOrdering.fst(33,4-33,28)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.LexicographicOrdering.fst(30,16-30,31); use=FStar.LexicographicOrdering.fst(33,4-33,28)
              (or
               label_2
               ;; def=FStar.LexicographicOrdering.fst(30,16-30,31); use=FStar.LexicographicOrdering.fst(33,4-33,28)
               (Valid
                ;; def=FStar.LexicographicOrdering.fst(30,16-30,31); use=FStar.LexicographicOrdering.fst(33,4-33,28)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok a) @x0) @x1)
                  @x2)
                 @x4))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.LexicographicOrdering.fst(33,4-33,28)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.LexicographicOrdering.fst(33,4-33,28)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.LexicographicOrdering.fst(33,4-33,28)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.LexicographicOrdering.fst(33,4-33,28)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.LexicographicOrdering.fst(33,4-33,28)
         (and
          ;; def=FStar.LexicographicOrdering.fst(33,11-33,28); use=FStar.LexicographicOrdering.fst(33,11-33,28)
          (or
           label_3
           ;; def=FStar.LexicographicOrdering.fst(33,11-33,28); use=FStar.LexicographicOrdering.fst(33,11-33,28)
           (Valid
            ;; def=FStar.LexicographicOrdering.fst(33,11-33,28); use=FStar.LexicographicOrdering.fst(33,11-33,28)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok a) @x0) @x1)
              @x3)
             @x4)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.LexicographicOrdering.fst(33,4-33,28)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 Prims.unit)
              ;; def=FStar.LexicographicOrdering.fst(33,11-33,28); use=FStar.LexicographicOrdering.fst(33,4-33,10)
              (Valid
               ;; def=FStar.LexicographicOrdering.fst(33,11-33,28); use=FStar.LexicographicOrdering.fst(33,4-33,10)
               (ApplyTT
                (ApplyTT
                 (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok a) @x0) @x1)
                 @x3)
                @x4)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.LexicographicOrdering.fst(33,4-33,28)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.LexicographicOrdering.fst(33,4-33,28)
              (ApplyTT @x5 @x6)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.LexicographicOrdering.closure_transitive, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.LexicographicOrdering.lex_t (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.LexicographicOrdering.lex_t@tok (Universe Universe) Term)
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
; Constructor
(declare-fun FStar.WellFounded.AccIntro (Universe Term Term Term Term) Term)
; Projector
(declare-fun FStar.WellFounded.AccIntro_@0 (Term) Universe)
; Projector
(declare-fun FStar.WellFounded.AccIntro_@a (Term) Term)
; Projector
(declare-fun FStar.WellFounded.AccIntro_@access_smaller (Term) Term)
; Projector
(declare-fun FStar.WellFounded.AccIntro_@r (Term) Term)
; Projector
(declare-fun FStar.WellFounded.AccIntro_@x (Term) Term)
; Constructor
(declare-fun FStar.WellFounded.acc (Universe Term Term Term) Term)
; token
(declare-fun FStar.WellFounded.acc@tok (Universe) Term)
(declare-fun FStar.WellFounded.well_founded (Universe Term Term) Term)
; Constructor
(declare-fun Prims.Mkdtuple2 (Universe Universe Term Term Term Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@0 (Term) Universe)
; Projector
(declare-fun Prims.Mkdtuple2_@1 (Term) Universe)
; Projector
(declare-fun Prims.Mkdtuple2_@_1 (Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@_2 (Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@a (Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@b (Term) Term)
(declare-fun Prims.bool () Term)
; Constructor
(declare-fun Prims.dtuple2 (Universe Universe Term Term) Term)
; token
(declare-fun Prims.dtuple2@tok (Universe Universe) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_or (Term Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 (Term Universe Universe Term) Term)
(declare-fun Tm_abs_46385278e6735e4f66216d13fd2de4eb (Universe Universe Term Term Term Term) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; r_a: binrel a -> r_b: (x: a -> binrel (b x)) -> binrel (x: a & b x)
(declare-fun Tm_arrow_681c878ffec490178587d9f30ee8ad5a (Universe Universe) Term)
; x: a -> acc r x
(declare-fun Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2 (Term Universe Term) Term)
; y: a -> _: Prims.squash (r y x) -> acc r y
(declare-fun Tm_arrow_a9e85a3918e66f51367761b28deb0e14 (Term Term Term Universe) Term)
; x: a -> binrel (b x)
(declare-fun Tm_arrow_bb074318a2006f6490fd85adc80d67dd (Term Universe Term Universe) Term)
; _: x: a & b x -> _: x: a & b x -> prop
(declare-fun Tm_arrow_f6fa696a0ff5a9664067c53fb278a68a (Universe Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
; Discriminator definition
(define-fun is-FStar.WellFounded.AccIntro ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 114)
  (=
   __@x0
   (FStar.WellFounded.AccIntro
    (FStar.WellFounded.AccIntro_@0 __@x0)
    (FStar.WellFounded.AccIntro_@a __@x0)
    (FStar.WellFounded.AccIntro_@r __@x0)
    (FStar.WellFounded.AccIntro_@x __@x0)
    (FStar.WellFounded.AccIntro_@access_smaller __@x0)))))
; Discriminator definition
(define-fun is-Prims.Mkdtuple2 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 266)
  (=
   __@x0
   (Prims.Mkdtuple2
    (Prims.Mkdtuple2_@0 __@x0)
    (Prims.Mkdtuple2_@1 __@x0)
    (Prims.Mkdtuple2_@a __@x0)
    (Prims.Mkdtuple2_@b __@x0)
    (Prims.Mkdtuple2_@_1 __@x0)
    (Prims.Mkdtuple2_@_2 __@x0)))))
; kick_partial_app
;;; Fact-ids: Name FStar.LexicographicOrdering.closure_transitive; Namespace FStar.LexicographicOrdering
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
    :qid @kick_partial_app_377b048a3a80a7e8631ba24b57f3155a))
  :named @kick_partial_app_377b048a3a80a7e8631ba24b57f3155a))
; interpretation_Tm_arrow_681c878ffec490178587d9f30ee8ad5a
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(50,12-53,34); use=FStar.LexicographicOrdering.fsti(50,14-53,34)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_681c878ffec490178587d9f30ee8ad5a @u1 @u2))
     (and
      ;; def=FStar.LexicographicOrdering.fsti(50,12-53,34); use=FStar.LexicographicOrdering.fsti(50,14-53,34)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x6 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x3 @u2 @x4 @u1)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)
          (FStar.WellFounded.binrel
           (U_max @u2 @u1)
           (Prims.dtuple2 @u1 @u2 @x3 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4)))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_681c878ffec490178587d9f30ee8ad5a.1))
      (IsTotFun @x0)
      ;; def=FStar.LexicographicOrdering.fsti(50,12-53,34); use=FStar.LexicographicOrdering.fsti(50,14-53,34)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_681c878ffec490178587d9f30ee8ad5a.2))
      ;; def=FStar.LexicographicOrdering.fsti(50,12-53,34); use=FStar.LexicographicOrdering.fsti(50,14-53,34)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_681c878ffec490178587d9f30ee8ad5a.3))
      ;; def=FStar.LexicographicOrdering.fsti(50,12-53,34); use=FStar.LexicographicOrdering.fsti(50,14-53,34)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_681c878ffec490178587d9f30ee8ad5a.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_681c878ffec490178587d9f30ee8ad5a @u1 @u2)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_681c878ffec490178587d9f30ee8ad5a))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_681c878ffec490178587d9f30ee8ad5a))
; interpretation_Tm_arrow_bb074318a2006f6490fd85adc80d67dd
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(50,12-52,31); use=FStar.LexicographicOrdering.fsti(52,10-52,31)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x1 @u2 @x3 @u4))
     (and
      ;; def=FStar.LexicographicOrdering.fsti(50,12-52,31); use=FStar.LexicographicOrdering.fsti(52,10-52,31)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (FStar.WellFounded.binrel @u2 (ApplyTT @x3 @x5))))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_bb074318a2006f6490fd85adc80d67dd.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x1 @u2 @x3 @u4)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_bb074318a2006f6490fd85adc80d67dd))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_bb074318a2006f6490fd85adc80d67dd))
; interpretation_Tm_arrow_f6fa696a0ff5a9664067c53fb278a68a
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(53,23-53,34); use=FStar.LexicographicOrdering.fsti(53,23-53,34)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f6fa696a0ff5a9664067c53fb278a68a @u1 @u2 @x3 @x4))
     (and
      ;; def=FStar.LexicographicOrdering.fsti(53,23-53,34); use=FStar.LexicographicOrdering.fsti(53,23-53,34)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType
           @x5
           (Prims.dtuple2 @u1 @u2 @x3 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4)))
          (HasType
           @x6
           (Prims.dtuple2 @u1 @u2 @x3 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4))))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_f6fa696a0ff5a9664067c53fb278a68a.1))
      (IsTotFun @x0)
      ;; def=FStar.LexicographicOrdering.fsti(53,23-53,34); use=FStar.LexicographicOrdering.fsti(53,23-53,34)
      (forall ((@x5 Term))
       (! (implies
         (HasType
          @x5
          (Prims.dtuple2 @u1 @u2 @x3 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4)))
         (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_f6fa696a0ff5a9664067c53fb278a68a.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f6fa696a0ff5a9664067c53fb278a68a @u1 @u2 @x3 @x4)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_f6fa696a0ff5a9664067c53fb278a68a))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_f6fa696a0ff5a9664067c53fb278a68a))
; interpretation_Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2
;;; Fact-ids: Name FStar.WellFounded.well_founded; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(44,19-44,64); use=FStar.WellFounded.fst(44,52-44,64)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2 @x1 @u2 @x3))
     (and
      ;; def=FStar.WellFounded.fst(44,19-44,64); use=FStar.WellFounded.fst(44,52-44,64)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (FStar.WellFounded.acc @u2 @x1 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.WellFounded_interpretation_Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2 @x1 @u2 @x3)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2))
  :named FStar.WellFounded_interpretation_Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2))
; interpretation_Tm_arrow_a9e85a3918e66f51367761b28deb0e14
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(37,11-38,63); use=FStar.WellFounded.fst(38,33-38,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a9e85a3918e66f51367761b28deb0e14 @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.WellFounded.fst(37,11-38,63); use=FStar.WellFounded.fst(38,33-38,63)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 (Prims.squash (ApplyTT (ApplyTT @x2 @x5) @x3))))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) (FStar.WellFounded.acc @u4 @x1 @x2 @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.WellFounded_interpretation_Tm_arrow_a9e85a3918e66f51367761b28deb0e14.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(37,11-38,63); use=FStar.WellFounded.fst(38,33-38,63)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.WellFounded_interpretation_Tm_arrow_a9e85a3918e66f51367761b28deb0e14.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a9e85a3918e66f51367761b28deb0e14 @x1 @x2 @x3 @u4)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_a9e85a3918e66f51367761b28deb0e14))
  :named FStar.WellFounded_interpretation_Tm_arrow_a9e85a3918e66f51367761b28deb0e14))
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
; Assumption: Prims.dtuple2__uu___haseq
;;; Fact-ids: Name Prims.dtuple2__uu___haseq; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x2 (Tm_type @u0))
        (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
        (forall ((@x4 Term) (@x5 Term))
         (! (implies
           (and (HasType @x4 @x2) (HasType @x5 (ApplyTT @x3 @x4)))
           (and (Valid (Prims.hasEq @u0 @x2)) (Valid (Prims.hasEq @u1 (ApplyTT @x3 @x4)))))
          :qid assumption_Prims.dtuple2__uu___haseq.2)))
       (Valid (Prims.hasEq (U_max @u0 @u1) (Prims.dtuple2 @u0 @u1 @x2 @x3))))
      :pattern ((Prims.hasEq (U_max @u0 @u1) (Prims.dtuple2 @u0 @u1 @x2 @x3)))
      :qid assumption_Prims.dtuple2__uu___haseq.1))
    :qid assumption_Prims.dtuple2__uu___haseq))
  :named assumption_Prims.dtuple2__uu___haseq))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 132 (Term_constr_id (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple2))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple2))
; Constructor distinct
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 114 (Term_constr_id (FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.WellFounded.AccIntro))
  :named constructor_distinct_FStar.WellFounded.AccIntro))
; Constructor distinct
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(37,5-37,8); use=FStar.WellFounded.fst(37,5-37,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 105 (Term_constr_id (FStar.WellFounded.acc @u0 @x1 @x2 @x3)))
    :pattern ((FStar.WellFounded.acc @u0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.WellFounded.acc))
  :named constructor_distinct_FStar.WellFounded.acc))
; Constructor distinct
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 266 (Term_constr_id (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_Prims.Mkdtuple2))
  :named constructor_distinct_Prims.Mkdtuple2))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 257 (Term_constr_id (Prims.dtuple2 @u0 @u1 @x2 @x3)))
    :pattern ((Prims.dtuple2 @u0 @u1 @x2 @x3))
    :qid constructor_distinct_Prims.dtuple2))
  :named constructor_distinct_Prims.dtuple2))
; data constructor typing elim
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5)
      (FStar.WellFounded.acc @u1 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (FStar.WellFounded.binrel @u1 @x6))
      (HasTypeFuel @u0 @x8 @x6)
      (HasTypeFuel @u0 @x5 (Tm_arrow_a9e85a3918e66f51367761b28deb0e14 @x6 @x7 @x8 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5)
       (FStar.WellFounded.acc @u1 @x6 @x7 @x8)))
    :qid data_elim_FStar.WellFounded.AccIntro))
  :named data_elim_FStar.WellFounded.AccIntro))
; data constructor typing elim
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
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
      (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (Prims.dtuple2 @u1 @u2 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x8 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x7 @u2 @u1))
      (HasTypeFuel @u0 @x5 @x7)
      (HasTypeFuel @u0 @x6 (ApplyTT @x8 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (Prims.dtuple2 @u1 @u2 @x7 @x8)))
    :qid data_elim_Prims.Mkdtuple2))
  :named data_elim_Prims.Mkdtuple2))
; data constructor typing intro
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.WellFounded.binrel @u1 @x2))
      (HasTypeFuel @u0 @x4 @x2)
      (HasTypeFuel @u0 @x5 (Tm_arrow_a9e85a3918e66f51367761b28deb0e14 @x2 @x3 @x4 @u1)))
     (HasTypeFuel
      @u0
      (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5)
      (FStar.WellFounded.acc @u1 @x2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5)
       (FStar.WellFounded.acc @u1 @x2 @x3 @x4)))
    :qid data_typing_intro_FStar.WellFounded.AccIntro@tok))
  :named data_typing_intro_FStar.WellFounded.AccIntro@tok))
; data constructor typing intro
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
      (HasTypeFuel @u0 @x5 @x3)
      (HasTypeFuel @u0 @x6 (ApplyTT @x4 @x5)))
     (HasTypeFuel @u0 (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6) (Prims.dtuple2 @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel @u0 (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6) (Prims.dtuple2 @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_Prims.Mkdtuple2@tok))
  :named data_typing_intro_Prims.Mkdtuple2@tok))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.LexicographicOrdering.lex_t
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(50,4-50,9); use=FStar.LexicographicOrdering.fsti(50,4-50,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.LexicographicOrdering.lex_t @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_abs_46385278e6735e4f66216d13fd2de4eb @u0 @u1 @x2 @x3 @x4 @x5))
    :pattern ((FStar.LexicographicOrdering.lex_t @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.LexicographicOrdering.lex_t))
  :named equation_FStar.LexicographicOrdering.lex_t))
; Equation for FStar.WellFounded.well_founded
;;; Fact-ids: Name FStar.WellFounded.well_founded; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(44,4-44,16); use=FStar.WellFounded.fst(44,4-44,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.WellFounded.well_founded @u0 @x1 @x2)
     (Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2 @x1 @u0 @x2))
    :pattern ((FStar.WellFounded.well_founded @u0 @x1 @x2))
    :qid equation_FStar.WellFounded.well_founded))
  :named equation_FStar.WellFounded.well_founded))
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
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! (forall ((@u0 Universe))
   (! (= 106 (Term_constr_id (FStar.WellFounded.acc@tok @u0)))
    :pattern ((FStar.WellFounded.acc@tok @u0))
    :qid fresh_token_FStar.WellFounded.acc@tok))
  :named fresh_token_FStar.WellFounded.acc@tok))
; fresh token
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 258 (Term_constr_id (Prims.dtuple2@tok @u0 @u1)))
    :pattern ((Prims.dtuple2@tok @u0 @u1))
    :qid fresh_token_Prims.dtuple2@tok))
  :named fresh_token_Prims.dtuple2@tok))
; inversion axiom
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(37,5-37,8); use=FStar.WellFounded.fst(37,5-37,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.WellFounded.acc @u2 @x3 @x4 @x5))
     (and
      (is-FStar.WellFounded.AccIntro @x1)
      (= @u2 (FStar.WellFounded.AccIntro_@0 @x1))
      (= @x3 (FStar.WellFounded.AccIntro_@a @x1))
      (= @x4 (FStar.WellFounded.AccIntro_@r @x1))
      (= @x5 (FStar.WellFounded.AccIntro_@x @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.WellFounded.acc @u2 @x3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.WellFounded.acc))
  :named fuel_guarded_inversion_FStar.WellFounded.acc))
; inversion axiom
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Prims.dtuple2 @u2 @u3 @x4 @x5))
     (and
      (is-Prims.Mkdtuple2 @x1)
      (= @u2 (Prims.Mkdtuple2_@0 @x1))
      (= @u3 (Prims.Mkdtuple2_@1 @x1))
      (= @x4 (Prims.Mkdtuple2_@a @x1))
      (= @x5 (Prims.Mkdtuple2_@b @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Prims.dtuple2 @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_Prims.dtuple2))
  :named fuel_guarded_inversion_Prims.dtuple2))
; function token typing
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(50,4-50,9); use=FStar.LexicographicOrdering.fsti(50,4-50,9)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.LexicographicOrdering.lex_t@tok @u0 @u1)
     (Tm_arrow_681c878ffec490178587d9f30ee8ad5a @u0 @u1))
    :pattern ((FStar.LexicographicOrdering.lex_t@tok @u0 @u1))
    :qid function_token_typing_FStar.LexicographicOrdering.lex_t))
  :named function_token_typing_FStar.LexicographicOrdering.lex_t))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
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
; interpretation_Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(53,30-53,33); use=FStar.LexicographicOrdering.fsti(53,30-53,33)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (= (ApplyTT (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x1 @u2 @u3 @x4) @x0) (ApplyTT @x4 @x0))
    :pattern ((ApplyTT (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x1 @u2 @u3 @x4) @x0))
    :qid interpretation_Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93))
  :named interpretation_Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93))
; interpretation_Tm_abs_46385278e6735e4f66216d13fd2de4eb
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(55,4-56,30); use=FStar.LexicographicOrdering.fsti(55,4-56,30)
  (forall
    ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_46385278e6735e4f66216d13fd2de4eb @u2 @u3 @x4 @x5 @x6 @x7) @x0) @x1)
     (let
       ((@lb8
         (FStar.Pervasives.Native.Mktuple2
          (U_max @u3 @u2)
          (U_max @u3 @u2)
          (Prims.dtuple2 @u2 @u3 @x4 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x4 @u3 @u2 @x5))
          (Prims.dtuple2 @u2 @u3 @x4 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x4 @u3 @u2 @x5))
          @x0
          @x1)))
      (Prims.l_or
       (ApplyTT
        (ApplyTT @x6 (Prims.Mkdtuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb8)))
        (Prims.Mkdtuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb8)))
       (Prims.l_and
        (Prims.eq2
         @u2
         @x4
         (Prims.Mkdtuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb8))
         (Prims.Mkdtuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb8)))
        (ApplyTT
         (ApplyTT
          (ApplyTT @x7 (Prims.Mkdtuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb8)))
          (Prims.Mkdtuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb8)))
         (Prims.Mkdtuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb8)))))))
    :pattern
     ((ApplyTT (ApplyTT (Tm_abs_46385278e6735e4f66216d13fd2de4eb @u2 @u3 @x4 @x5 @x6 @x7) @x0) @x1))
    :qid interpretation_Tm_abs_46385278e6735e4f66216d13fd2de4eb))
  :named interpretation_Tm_abs_46385278e6735e4f66216d13fd2de4eb))
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! (and
   ;; def=FStar.WellFounded.fst(37,5-37,8); use=FStar.WellFounded.fst(37,5-37,8)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.WellFounded.acc@tok @u0))
     :pattern ((FStar.WellFounded.acc@tok @u0))
     :qid kinding_FStar.WellFounded.acc@tok))
   ;; def=FStar.WellFounded.fst(37,5-37,8); use=FStar.WellFounded.fst(37,5-37,8)
   (forall ((@u0 Universe) (@x1 Term))
    (! (IsTotFun (ApplyTT (FStar.WellFounded.acc@tok @u0) @x1))
     :pattern ((ApplyTT (FStar.WellFounded.acc@tok @u0) @x1))
     :qid kinding_FStar.WellFounded.acc@tok.1))
   ;; def=FStar.WellFounded.fst(37,5-37,8); use=FStar.WellFounded.fst(37,5-37,8)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (FStar.WellFounded.acc@tok @u0) @x1) @x2))
     :pattern ((ApplyTT (ApplyTT (FStar.WellFounded.acc@tok @u0) @x1) @x2))
     :qid kinding_FStar.WellFounded.acc@tok.2))
   ;; def=FStar.WellFounded.fst(37,5-37,8); use=FStar.WellFounded.fst(37,5-37,8)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x1 (Tm_type @u0))
       (HasType @x2 (FStar.WellFounded.binrel @u0 @x1))
       (HasType @x3 @x1))
      (HasType (FStar.WellFounded.acc @u0 @x1 @x2 @x3) (Tm_type @u0)))
     :pattern ((FStar.WellFounded.acc @u0 @x1 @x2 @x3))
     :qid kinding_FStar.WellFounded.acc@tok.3)))
  :named kinding_FStar.WellFounded.acc@tok))
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! (and
   ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (Prims.dtuple2@tok @u0 @u1))
     :pattern ((Prims.dtuple2@tok @u0 @u1))
     :qid kinding_Prims.dtuple2@tok))
   ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2))
     :qid kinding_Prims.dtuple2@tok.1))
   ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x2 (Tm_type @u0))
       (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0)))
      (HasType (Prims.dtuple2 @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((Prims.dtuple2 @u0 @u1 @x2 @x3))
     :qid kinding_Prims.dtuple2@tok.2)))
  :named kinding_Prims.dtuple2@tok))
; kinding_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,14-471,42); use=Prims.fst(471,28-471,42)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 @u1 @u2)
     (Tm_type (U_max @u2 (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 @u1 @u2)
       (Tm_type (U_max @u2 (U_succ @u1)))))
    :qid kinding_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
  :named kinding_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
; kinding_Tm_arrow_681c878ffec490178587d9f30ee8ad5a
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(50,12-53,34); use=FStar.LexicographicOrdering.fsti(50,14-53,34)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_681c878ffec490178587d9f30ee8ad5a @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_681c878ffec490178587d9f30ee8ad5a @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_681c878ffec490178587d9f30ee8ad5a))
  :named kinding_Tm_arrow_681c878ffec490178587d9f30ee8ad5a))
; kinding_Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2
;;; Fact-ids: Name FStar.WellFounded.well_founded; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(44,19-44,64); use=FStar.WellFounded.fst(44,52-44,64)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2 @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2 @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2))
  :named kinding_Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2))
; kinding_Tm_arrow_a9e85a3918e66f51367761b28deb0e14
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(37,11-38,63); use=FStar.WellFounded.fst(38,33-38,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_a9e85a3918e66f51367761b28deb0e14 @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_a9e85a3918e66f51367761b28deb0e14 @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_a9e85a3918e66f51367761b28deb0e14))
  :named kinding_Tm_arrow_a9e85a3918e66f51367761b28deb0e14))
; kinding_Tm_arrow_bb074318a2006f6490fd85adc80d67dd
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(50,12-52,31); use=FStar.LexicographicOrdering.fsti(52,10-52,31)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x0 @u1 @x2 @u3) (Tm_type (U_max @u1 @u3)))
    :pattern
     ((HasType (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x0 @u1 @x2 @u3) (Tm_type (U_max @u1 @u3))))
    :qid kinding_Tm_arrow_bb074318a2006f6490fd85adc80d67dd))
  :named kinding_Tm_arrow_bb074318a2006f6490fd85adc80d67dd))
; kinding_Tm_arrow_f6fa696a0ff5a9664067c53fb278a68a
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(53,23-53,34); use=FStar.LexicographicOrdering.fsti(53,23-53,34)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_f6fa696a0ff5a9664067c53fb278a68a @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_f6fa696a0ff5a9664067c53fb278a68a @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_f6fa696a0ff5a9664067c53fb278a68a))
  :named kinding_Tm_arrow_f6fa696a0ff5a9664067c53fb278a68a))
; \/ interpretation
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (or (Valid @x0) (Valid @x1)) (Valid (Prims.l_or @x0 @x1)))
    :pattern ((Prims.l_or @x0 @x1))
    :qid l_or-interp))
  :named l_or-interp))
; Lemma: FStar.LexicographicOrdering.closure_transitive
;;; Fact-ids: Name FStar.LexicographicOrdering.closure_transitive; Namespace FStar.LexicographicOrdering
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.WellFounded.binrel @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1)
      (HasType @x5 @x1)
      ;; def=FStar.LexicographicOrdering.fst(28,16-28,31); use=FStar.LexicographicOrdering.fst(28,16-28,31)
      (Valid
       ;; def=FStar.LexicographicOrdering.fst(28,16-28,31); use=FStar.LexicographicOrdering.fst(28,16-28,31)
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2) @x3)
        @x4))
      ;; def=FStar.LexicographicOrdering.fst(29,16-29,23); use=FStar.LexicographicOrdering.fst(29,16-29,23)
      (Valid
       ;; def=FStar.LexicographicOrdering.fst(29,16-29,23); use=FStar.LexicographicOrdering.fst(29,16-29,23)
       (ApplyTT (ApplyTT @x2 @x4) @x5)))
     ;; def=FStar.LexicographicOrdering.fst(30,16-30,31); use=FStar.LexicographicOrdering.fst(30,16-30,31)
     (Valid
      ;; def=FStar.LexicographicOrdering.fst(30,16-30,31); use=FStar.LexicographicOrdering.fst(30,16-30,31)
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2) @x3)
       @x5)))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2) @x3)
       @x4)
      (ApplyTT (ApplyTT @x2 @x4) @x5))
    :qid lemma_FStar.LexicographicOrdering.closure_transitive))
  :named lemma_FStar.LexicographicOrdering.closure_transitive))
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
; Projection inverse
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.WellFounded.AccIntro_@0 (FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.WellFounded.AccIntro_@0))
  :named projection_inverse_FStar.WellFounded.AccIntro_@0))
; Projection inverse
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.WellFounded.AccIntro_@a (FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4)) @x1)
    :pattern ((FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.WellFounded.AccIntro_@a))
  :named projection_inverse_FStar.WellFounded.AccIntro_@a))
; Projection inverse
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.WellFounded.AccIntro_@access_smaller (FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4))
     @x4)
    :pattern ((FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.WellFounded.AccIntro_@access_smaller))
  :named projection_inverse_FStar.WellFounded.AccIntro_@access_smaller))
; Projection inverse
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.WellFounded.AccIntro_@r (FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.WellFounded.AccIntro_@r))
  :named projection_inverse_FStar.WellFounded.AccIntro_@r))
; Projection inverse
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.WellFounded.AccIntro_@x (FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.WellFounded.AccIntro_@x))
  :named projection_inverse_FStar.WellFounded.AccIntro_@x))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@0 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @u0)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@0))
  :named projection_inverse_Prims.Mkdtuple2_@0))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@1 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @u1)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@1))
  :named projection_inverse_Prims.Mkdtuple2_@1))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@_1 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x4)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@_1))
  :named projection_inverse_Prims.Mkdtuple2_@_1))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@_2 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x5)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@_2))
  :named projection_inverse_Prims.Mkdtuple2_@_2))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@a (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x2)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@a))
  :named projection_inverse_Prims.Mkdtuple2_@a))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@b (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x3)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@b))
  :named projection_inverse_Prims.Mkdtuple2_@b))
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
; refinement kinding
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
; subterm ordering
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5)
      (FStar.WellFounded.acc @u1 @x6 @x7 @x8))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x5
       (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5)
       (FStar.WellFounded.acc @u1 @x6 @x7 @x8)))
    :qid subterm_ordering_FStar.WellFounded.AccIntro))
  :named subterm_ordering_FStar.WellFounded.AccIntro))
; subterm ordering
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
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
      (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (Prims.dtuple2 @u1 @u2 @x7 @x8))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (Prims.dtuple2 @u1 @u2 @x7 @x8)))
    :qid subterm_ordering_Prims.Mkdtuple2))
  :named subterm_ordering_Prims.Mkdtuple2))
; Name-token correspondence
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(50,4-50,9); use=FStar.LexicographicOrdering.fsti(50,4-50,9)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.LexicographicOrdering.fsti(50,4-50,9); use=FStar.LexicographicOrdering.fsti(50,4-50,9)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t@tok @u0 @u1) @x2) @x3) @x4)
        @x5)
       (FStar.LexicographicOrdering.lex_t @u0 @u1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t@tok @u0 @u1) @x2) @x3) @x4)
         @x5))
      :pattern ((FStar.LexicographicOrdering.lex_t @u0 @u1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_FStar.LexicographicOrdering.lex_t.1))
    :pattern ((FStar.LexicographicOrdering.lex_t@tok @u0 @u1))
    :qid token_correspondence_FStar.LexicographicOrdering.lex_t))
  :named token_correspondence_FStar.LexicographicOrdering.lex_t))
; name-token correspondence
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(37,5-37,8); use=FStar.WellFounded.fst(37,5-37,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (FStar.WellFounded.acc@tok @u0) @x1) @x2) @x3)
     (FStar.WellFounded.acc @u0 @x1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.WellFounded.acc@tok @u0) @x1) @x2) @x3))
    :pattern ((FStar.WellFounded.acc @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.WellFounded.acc@tok))
  :named token_correspondence_FStar.WellFounded.acc@tok))
; name-token correspondence
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= (ApplyTT (ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2) @x3) (Prims.dtuple2 @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2) @x3))
    :pattern ((Prims.dtuple2 @u0 @u1 @x2 @x3))
    :qid token_correspondence_Prims.dtuple2@tok))
  :named token_correspondence_Prims.dtuple2@tok))
; free var typing
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(50,4-50,9); use=FStar.LexicographicOrdering.fsti(50,4-50,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (FStar.WellFounded.binrel @u0 @x2))
      (HasType @x5 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x2 @u1 @x3 @u0)))
     (HasType
      (FStar.LexicographicOrdering.lex_t @u0 @u1 @x2 @x3 @x4 @x5)
      (FStar.WellFounded.binrel
       (U_max @u1 @u0)
       (Prims.dtuple2 @u0 @u1 @x2 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x2 @u1 @u0 @x3)))))
    :pattern ((FStar.LexicographicOrdering.lex_t @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.LexicographicOrdering.lex_t))
  :named typing_FStar.LexicographicOrdering.lex_t))
; free var typing
;;; Fact-ids: Name FStar.WellFounded.well_founded; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(44,4-44,16); use=FStar.WellFounded.fst(44,4-44,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.WellFounded.binrel @u0 @x1)))
     (HasType (FStar.WellFounded.well_founded @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.WellFounded.well_founded @u0 @x1 @x2))
    :qid typing_FStar.WellFounded.well_founded))
  :named typing_FStar.WellFounded.well_founded))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
;;; Fact-ids: Name Prims.guard_free; Namespace Prims
(assert
 (! ;; def=Prims.fst(312,5-312,15); use=Prims.fst(312,5-312,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.guard_free @x0) Prims.prop))
    :pattern ((Prims.guard_free @x0))
    :qid typing_Prims.guard_free))
  :named typing_Prims.guard_free))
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
; free var typing
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.squash @x0) (Tm_type U_zero)))
    :pattern ((Prims.squash @x0))
    :qid typing_Prims.squash))
  :named typing_Prims.squash))
; typing_Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(53,30-53,33); use=FStar.LexicographicOrdering.fsti(53,30-53,33)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term))
   (! (HasType
     (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x0 @u1 @u2 @x3)
     (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 @u1 @u2))
    :pattern ((Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x0 @u1 @u2 @x3))
    :qid typing_Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93))
  :named typing_Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93))
; typing_Tm_abs_46385278e6735e4f66216d13fd2de4eb
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(55,4-56,30); use=FStar.LexicographicOrdering.fsti(55,4-56,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_46385278e6735e4f66216d13fd2de4eb @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_f6fa696a0ff5a9664067c53fb278a68a @u0 @u1 @x2 @x3))
    :pattern ((Tm_abs_46385278e6735e4f66216d13fd2de4eb @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_46385278e6735e4f66216d13fd2de4eb))
  :named typing_Tm_abs_46385278e6735e4f66216d13fd2de4eb))
; well-founded ordering on codomain
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
    (forall ((@x9 Term) (@x10 Term))
     (! (implies
       (and
        (HasTypeFuel
         @u0
         (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5)
         (FStar.WellFounded.acc @u1 @x2 @x3 @x4))
        (HasType @x9 @x2)
        (HasType @x10 (Prims.squash (ApplyTT (ApplyTT @x3 @x9) @x4))))
       (Valid
        (Prims.precedes
         U_zero
         U_zero
         Prims.lex_t
         Prims.lex_t
         (ApplyTT (ApplyTT @x5 @x9) @x10)
         (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5))))
      :pattern
       ((Valid
         (Prims.precedes
          U_zero
          U_zero
          Prims.lex_t
          Prims.lex_t
          (ApplyTT (ApplyTT @x5 @x9) @x10)
          (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5))))
      :qid well_founded_ordering_on_codomain_FStar.WellFounded.AccIntro.1))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5)
       (FStar.WellFounded.acc @u1 @x6 @x7 @x8)))
    :qid well_founded_ordering_on_codomain_FStar.WellFounded.AccIntro))
  :named well_founded_ordering_on_codomain_FStar.WellFounded.AccIntro))
(push) ;; push{1
; universe local constant
(declare-fun uu___2820 () Universe)
; universe local constant
(declare-fun uu___2819 () Universe)
; a : Type (Type)
(declare-fun x_57ab93d61de8f4a5efd37cb481ff6cfd_2 () Term)
; binder_x_57ab93d61de8f4a5efd37cb481ff6cfd_2
;;; Fact-ids: 
(assert
 (! (HasType x_57ab93d61de8f4a5efd37cb481ff6cfd_2 (Tm_type uu___2820))
  :named binder_x_57ab93d61de8f4a5efd37cb481ff6cfd_2))
; b : _: a -> Type (_: a -> Type)
(declare-fun x_6577a5386f1b9e4dbb7283e29c112df7_3 () Term)
; _: a -> Type
(declare-fun Tm_arrow_c77767ccf3c407d24f406d07f4e9056a (Universe Universe) Term)
; kinding_Tm_arrow_c77767ccf3c407d24f406d07f4e9056a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(51,23-52,38); use=FStar.LexicographicOrdering.fst(52,25-52,38)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_c77767ccf3c407d24f406d07f4e9056a @u0 @u1)
     (Tm_type (U_max (U_succ @u0) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_c77767ccf3c407d24f406d07f4e9056a @u0 @u1)
       (Tm_type (U_max (U_succ @u0) @u1))))
    :qid kinding_Tm_arrow_c77767ccf3c407d24f406d07f4e9056a))
  :named kinding_Tm_arrow_c77767ccf3c407d24f406d07f4e9056a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(51,23-52,38); use=FStar.LexicographicOrdering.fst(52,25-52,38)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c77767ccf3c407d24f406d07f4e9056a @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c77767ccf3c407d24f406d07f4e9056a @u2 @u3)))
    :qid FStar.LexicographicOrdering_pre_typing_Tm_arrow_c77767ccf3c407d24f406d07f4e9056a))
  :named FStar.LexicographicOrdering_pre_typing_Tm_arrow_c77767ccf3c407d24f406d07f4e9056a))
; interpretation_Tm_arrow_c77767ccf3c407d24f406d07f4e9056a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(51,23-52,38); use=FStar.LexicographicOrdering.fst(52,25-52,38)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c77767ccf3c407d24f406d07f4e9056a @u1 @u2))
     (and
      ;; def=FStar.LexicographicOrdering.fst(51,23-52,38); use=FStar.LexicographicOrdering.fst(52,25-52,38)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
         (HasType (ApplyTT @x0 @x3) (Tm_type @u1)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_c77767ccf3c407d24f406d07f4e9056a.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c77767ccf3c407d24f406d07f4e9056a @u1 @u2)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_c77767ccf3c407d24f406d07f4e9056a))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_c77767ccf3c407d24f406d07f4e9056a))
; binder_x_6577a5386f1b9e4dbb7283e29c112df7_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_6577a5386f1b9e4dbb7283e29c112df7_3
   (Tm_arrow_c77767ccf3c407d24f406d07f4e9056a uu___2819 uu___2820))
  :named binder_x_6577a5386f1b9e4dbb7283e29c112df7_3))
; r_a : FStar.WellFounded.binrel a (FStar.WellFounded.binrel a)
(declare-fun x_fa6ada7c4454a5edb44c1fdb210326e0_4 () Term)
; binder_x_fa6ada7c4454a5edb44c1fdb210326e0_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_fa6ada7c4454a5edb44c1fdb210326e0_4
   (FStar.WellFounded.binrel uu___2820 x_57ab93d61de8f4a5efd37cb481ff6cfd_2))
  :named binder_x_fa6ada7c4454a5edb44c1fdb210326e0_4))
; r_b : x: a -> FStar.WellFounded.binrel (b x) (x: a -> FStar.WellFounded.binrel (b x))
(declare-fun x_9795dddf21cc661908841f704a21e326_5 () Term)
; x: a -> binrel (b x)
(declare-fun Tm_arrow_a96aadf354cebad0a7a4f6a3ad059ffe (Universe Universe) Term)
; kinding_Tm_arrow_a96aadf354cebad0a7a4f6a3ad059ffe
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(51,23-54,51); use=FStar.LexicographicOrdering.fst(54,30-54,51)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_a96aadf354cebad0a7a4f6a3ad059ffe @u0 @u1) (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType (Tm_arrow_a96aadf354cebad0a7a4f6a3ad059ffe @u0 @u1) (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_a96aadf354cebad0a7a4f6a3ad059ffe))
  :named kinding_Tm_arrow_a96aadf354cebad0a7a4f6a3ad059ffe))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(51,23-54,51); use=FStar.LexicographicOrdering.fst(54,30-54,51)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a96aadf354cebad0a7a4f6a3ad059ffe @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a96aadf354cebad0a7a4f6a3ad059ffe @u2 @u3)))
    :qid FStar.LexicographicOrdering_pre_typing_Tm_arrow_a96aadf354cebad0a7a4f6a3ad059ffe))
  :named FStar.LexicographicOrdering_pre_typing_Tm_arrow_a96aadf354cebad0a7a4f6a3ad059ffe))
; interpretation_Tm_arrow_a96aadf354cebad0a7a4f6a3ad059ffe
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(51,23-54,51); use=FStar.LexicographicOrdering.fst(54,30-54,51)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a96aadf354cebad0a7a4f6a3ad059ffe @u1 @u2))
     (and
      ;; def=FStar.LexicographicOrdering.fst(51,23-54,51); use=FStar.LexicographicOrdering.fst(54,30-54,51)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
         (HasType
          (ApplyTT @x0 @x3)
          (FStar.WellFounded.binrel @u1 (ApplyTT x_6577a5386f1b9e4dbb7283e29c112df7_3 @x3))))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_a96aadf354cebad0a7a4f6a3ad059ffe.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a96aadf354cebad0a7a4f6a3ad059ffe @u1 @u2)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_a96aadf354cebad0a7a4f6a3ad059ffe))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_a96aadf354cebad0a7a4f6a3ad059ffe))
; binder_x_9795dddf21cc661908841f704a21e326_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_9795dddf21cc661908841f704a21e326_5
   (Tm_arrow_a96aadf354cebad0a7a4f6a3ad059ffe uu___2819 uu___2820))
  :named binder_x_9795dddf21cc661908841f704a21e326_5))
; x : a (a)
(declare-fun x_b9372457e87d7a9ee5fcd30270687f72_6 () Term)
; binder_x_b9372457e87d7a9ee5fcd30270687f72_6
;;; Fact-ids: 
(assert
 (! (HasType x_b9372457e87d7a9ee5fcd30270687f72_6 x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
  :named binder_x_b9372457e87d7a9ee5fcd30270687f72_6))
; acc_x : FStar.WellFounded.acc r_a x (FStar.WellFounded.acc r_a x)
(declare-fun x_9a5b1193ace560ac30a1aa38ba9b7526_7 () Term)
; binder_x_9a5b1193ace560ac30a1aa38ba9b7526_7
;;; Fact-ids: 
(assert
 (! (HasType
   x_9a5b1193ace560ac30a1aa38ba9b7526_7
   (FStar.WellFounded.acc
    uu___2820
    x_57ab93d61de8f4a5efd37cb481ff6cfd_2
    x_fa6ada7c4454a5edb44c1fdb210326e0_4
    x_b9372457e87d7a9ee5fcd30270687f72_6))
  :named binder_x_9a5b1193ace560ac30a1aa38ba9b7526_7))
; wf_b : x0: a{FStar.ReflexiveTransitiveClosure.closure r_a x0 x} -> FStar.WellFounded.well_founded (r_b x0) (x0: a{FStar.ReflexiveTransitiveClosure.closure r_a x0 x} -> FStar.WellFounded.well_founded (r_b x0))
(declare-fun x_bec510ea6de61658a9367552e00fd57f_8 () Term)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
    :qid @kick_partial_app_d7dc2f9a57241e195f0487eff4e65d78))
  :named @kick_partial_app_d7dc2f9a57241e195f0487eff4e65d78))
(declare-fun Tm_refine_6769897f82b968082fe070cc2882f6f8 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(57,28-57,50); use=FStar.LexicographicOrdering.fst(57,28-57,50)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_6769897f82b968082fe070cc2882f6f8 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_6769897f82b968082fe070cc2882f6f8 @u0) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_6769897f82b968082fe070cc2882f6f8))
  :named refinement_kinding_Tm_refine_6769897f82b968082fe070cc2882f6f8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(57,28-57,50); use=FStar.LexicographicOrdering.fst(57,28-57,50)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6769897f82b968082fe070cc2882f6f8 @u2))
     (and
      (HasTypeFuel @u0 @x1 x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
      ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(57,33-57,49)
      (Valid
       ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(57,33-57,49)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.ReflexiveTransitiveClosure.closure@tok @u2)
           x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
          x_fa6ada7c4454a5edb44c1fdb210326e0_4)
         @x1)
        x_b9372457e87d7a9ee5fcd30270687f72_6))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6769897f82b968082fe070cc2882f6f8 @u2)))
    :qid refinement_interpretation_Tm_refine_6769897f82b968082fe070cc2882f6f8))
  :named refinement_interpretation_Tm_refine_6769897f82b968082fe070cc2882f6f8))
; haseq for Tm_refine_6769897f82b968082fe070cc2882f6f8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(57,28-57,50); use=FStar.LexicographicOrdering.fst(57,28-57,50)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_6769897f82b968082fe070cc2882f6f8 @u0)))
     (Valid (Prims.hasEq @u0 x_57ab93d61de8f4a5efd37cb481ff6cfd_2)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_6769897f82b968082fe070cc2882f6f8 @u0))))
    :qid haseqTm_refine_6769897f82b968082fe070cc2882f6f8))
  :named haseqTm_refine_6769897f82b968082fe070cc2882f6f8))
; x0: a{closure r_a x0 x} -> well_founded (r_b x0)
(declare-fun Tm_arrow_104cb7f8694ac8006e556a9ce5849571 (Universe Universe) Term)
; kinding_Tm_arrow_104cb7f8694ac8006e556a9ce5849571
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(57,28-57,75); use=FStar.LexicographicOrdering.fst(57,28-57,75)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_104cb7f8694ac8006e556a9ce5849571 @u0 @u1) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_104cb7f8694ac8006e556a9ce5849571 @u0 @u1) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_104cb7f8694ac8006e556a9ce5849571))
  :named kinding_Tm_arrow_104cb7f8694ac8006e556a9ce5849571))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(57,28-57,75); use=FStar.LexicographicOrdering.fst(57,28-57,75)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_104cb7f8694ac8006e556a9ce5849571 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_104cb7f8694ac8006e556a9ce5849571 @u2 @u3)))
    :qid FStar.LexicographicOrdering_pre_typing_Tm_arrow_104cb7f8694ac8006e556a9ce5849571))
  :named FStar.LexicographicOrdering_pre_typing_Tm_arrow_104cb7f8694ac8006e556a9ce5849571))
; interpretation_Tm_arrow_104cb7f8694ac8006e556a9ce5849571
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(57,28-57,75); use=FStar.LexicographicOrdering.fst(57,28-57,75)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_104cb7f8694ac8006e556a9ce5849571 @u1 @u2))
     (and
      ;; def=FStar.LexicographicOrdering.fst(57,28-57,75); use=FStar.LexicographicOrdering.fst(57,28-57,75)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_6769897f82b968082fe070cc2882f6f8 @u1))
         (HasType
          (ApplyTT @x0 @x3)
          (FStar.WellFounded.well_founded
           @u2
           (ApplyTT x_6577a5386f1b9e4dbb7283e29c112df7_3 @x3)
           (ApplyTT x_9795dddf21cc661908841f704a21e326_5 @x3))))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_104cb7f8694ac8006e556a9ce5849571.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_104cb7f8694ac8006e556a9ce5849571 @u1 @u2)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_104cb7f8694ac8006e556a9ce5849571))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_104cb7f8694ac8006e556a9ce5849571))
; binder_x_bec510ea6de61658a9367552e00fd57f_8
;;; Fact-ids: 
(assert
 (! (HasType
   x_bec510ea6de61658a9367552e00fd57f_8
   (Tm_arrow_104cb7f8694ac8006e556a9ce5849571 uu___2820 uu___2819))
  :named binder_x_bec510ea6de61658a9367552e00fd57f_8))
; y : b x (b x)
(declare-fun x_c114b77d9f3957eb5a8a408a950ab4e0_9 () Term)
; binder_x_c114b77d9f3957eb5a8a408a950ab4e0_9
;;; Fact-ids: 
(assert
 (! (HasType
   x_c114b77d9f3957eb5a8a408a950ab4e0_9
   (ApplyTT x_6577a5386f1b9e4dbb7283e29c112df7_3 x_b9372457e87d7a9ee5fcd30270687f72_6))
  :named binder_x_c114b77d9f3957eb5a8a408a950ab4e0_9))
; acc_y : FStar.WellFounded.acc (r_b x) y (FStar.WellFounded.acc (r_b x) y)
(declare-fun x_45b9a71badd5ba1b2b468da064f058c7_10 () Term)
; binder_x_45b9a71badd5ba1b2b468da064f058c7_10
;;; Fact-ids: 
(assert
 (! (HasType
   x_45b9a71badd5ba1b2b468da064f058c7_10
   (FStar.WellFounded.acc
    uu___2819
    (ApplyTT x_6577a5386f1b9e4dbb7283e29c112df7_3 x_b9372457e87d7a9ee5fcd30270687f72_6)
    (ApplyTT x_9795dddf21cc661908841f704a21e326_5 x_b9372457e87d7a9ee5fcd30270687f72_6)
    x_c114b77d9f3957eb5a8a408a950ab4e0_9))
  :named binder_x_45b9a71badd5ba1b2b468da064f058c7_10))
; t : x: a & b x (x: a & b x)
(declare-fun x_0129562037785c88291f1878be3c3743_11 () Term)

(declare-fun Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 (Universe Universe) Term)
; typing_Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(60,31-60,34); use=FStar.LexicographicOrdering.fst(60,31-60,34)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u0 @u1)
     (Tm_arrow_c77767ccf3c407d24f406d07f4e9056a @u0 @u1))
    :pattern ((Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u0 @u1))
    :qid typing_Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3))
  :named typing_Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3))
; interpretation_Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(60,31-60,34); use=FStar.LexicographicOrdering.fst(60,31-60,34)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (=
     (ApplyTT (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u1 @u2) @x0)
     (ApplyTT x_6577a5386f1b9e4dbb7283e29c112df7_3 @x0))
    :pattern ((ApplyTT (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u1 @u2) @x0))
    :qid interpretation_Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3))
  :named interpretation_Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3))
; binder_x_0129562037785c88291f1878be3c3743_11
;;; Fact-ids: 
(assert
 (! (HasType
   x_0129562037785c88291f1878be3c3743_11
   (Prims.dtuple2
    uu___2820
    uu___2819
    x_57ab93d61de8f4a5efd37cb481ff6cfd_2
    (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 uu___2819 uu___2820)))
  :named binder_x_0129562037785c88291f1878be3c3743_11))
; p_t : Prims.squash (FStar.LexicographicOrdering.lex_t r_a r_b t (| x, y |)) (Prims.squash (FStar.LexicographicOrdering.lex_t r_a r_b t (| x, y |)))
(declare-fun x_9a16b7efa1a7b7f7295c37c19b3446e0_12 () Term)


; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.LexicographicOrdering.lex_t @u0 @u1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t@tok @u0 @u1) @x2) @x3) @x4)
      @x5))
    :pattern ((FStar.LexicographicOrdering.lex_t @u0 @u1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_3b4347031db6239d0f91da9ab7efa197))
  :named @kick_partial_app_3b4347031db6239d0f91da9ab7efa197))
; binder_x_9a16b7efa1a7b7f7295c37c19b3446e0_12
;;; Fact-ids: 
(assert
 (! (HasType
   x_9a16b7efa1a7b7f7295c37c19b3446e0_12
   (Prims.squash
    (ApplyTT
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.LexicographicOrdering.lex_t@tok uu___2820 uu___2819)
          x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
         x_6577a5386f1b9e4dbb7283e29c112df7_3)
        x_fa6ada7c4454a5edb44c1fdb210326e0_4)
       x_9795dddf21cc661908841f704a21e326_5)
      x_0129562037785c88291f1878be3c3743_11)
     (Prims.Mkdtuple2
      uu___2820
      uu___2819
      x_57ab93d61de8f4a5efd37cb481ff6cfd_2
      (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 uu___2819 uu___2820)
      x_b9372457e87d7a9ee5fcd30270687f72_6
      x_c114b77d9f3957eb5a8a408a950ab4e0_9))))
  :named binder_x_9a16b7efa1a7b7f7295c37c19b3446e0_12))



(declare-fun Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(57,28-57,50); use=FStar.LexicographicOrdering.fst(57,28-57,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3))
  :named refinement_kinding_Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(57,28-57,50); use=FStar.LexicographicOrdering.fst(57,28-57,50)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(57,33-57,49)
      (Valid
       ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(57,33-57,49)
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u2) @x3) @x4) @x1)
        @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3))
  :named refinement_interpretation_Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3))
; haseq for Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(57,28-57,50); use=FStar.LexicographicOrdering.fst(57,28-57,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b344e635972df45b5f6dcb6ee7f62ab3))
  :named haseqTm_refine_b344e635972df45b5f6dcb6ee7f62ab3))
; x0: a{closure r_a x0 x} -> well_founded (r_b x0)
(declare-fun
 Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7
 (Universe Term Term Term Universe Term Term)
 Term)
; kinding_Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(57,28-57,75); use=FStar.LexicographicOrdering.fst(57,28-57,75)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u0 @x1 @x2 @x3 @u4 @x5 @x6)
     (Tm_type (U_max @u4 @u0)))
    :pattern
     ((HasType
       (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u0 @x1 @x2 @x3 @u4 @x5 @x6)
       (Tm_type (U_max @u4 @u0))))
    :qid kinding_Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7))
  :named kinding_Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(57,28-57,75); use=FStar.LexicographicOrdering.fst(57,28-57,75)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u2 @x3 @x4 @x5 @u6 @x7 @x8))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u2 @x3 @x4 @x5 @u6 @x7 @x8)))
    :qid FStar.LexicographicOrdering_pre_typing_Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7))
  :named FStar.LexicographicOrdering_pre_typing_Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7))
; interpretation_Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(57,28-57,75); use=FStar.LexicographicOrdering.fst(57,28-57,75)
  (forall
    ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u1 @x2 @x3 @x4 @u5 @x6 @x7))
     (and
      ;; def=FStar.LexicographicOrdering.fst(57,28-57,75); use=FStar.LexicographicOrdering.fst(57,28-57,75)
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 (Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3 @u1 @x2 @x3 @x4))
         (HasType
          (ApplyTT @x0 @x8)
          (FStar.WellFounded.well_founded @u5 (ApplyTT @x6 @x8) (ApplyTT @x7 @x8))))
        :pattern ((ApplyTT @x0 @x8))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u1 @x2 @x3 @x4 @u5 @x6 @x7)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7))





(declare-fun
 Tm_refine_d5cc783ce222f5a8d9f4138f30567d3d
 (Universe Universe Term Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(61,22-96,7); use=FStar.LexicographicOrdering.fst(61,22-96,7)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_refine_d5cc783ce222f5a8d9f4138f30567d3d @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_d5cc783ce222f5a8d9f4138f30567d3d @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d5cc783ce222f5a8d9f4138f30567d3d))
  :named refinement_kinding_Tm_refine_d5cc783ce222f5a8d9f4138f30567d3d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(61,22-96,7); use=FStar.LexicographicOrdering.fst(61,22-96,7)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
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
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_d5cc783ce222f5a8d9f4138f30567d3d @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Prims.squash
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t@tok @u2 @u3) @x4) @x8) @x5)
           @x9)
          @x10)
         (Prims.Mkdtuple2
          @u2
          @u3
          @x4
          (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x4 @u3 @u2 @x8)
          @x6
          @x11))))
      ;; def=FStar.LexicographicOrdering.fst(64,3-96,7); use=FStar.LexicographicOrdering.fst(64,3-96,7)
      ;; def=FStar.LexicographicOrdering.fst(64,3-96,7); use=FStar.LexicographicOrdering.fst(64,3-96,7)
      (Valid
       ;; def=FStar.LexicographicOrdering.fst(64,3-96,7); use=FStar.LexicographicOrdering.fst(64,3-96,7)
       (Prims.precedes
        @u2
        @u2
        (FStar.WellFounded.acc @u2 @x4 @x5 @x6)
        (FStar.WellFounded.acc
         @u2
         x_57ab93d61de8f4a5efd37cb481ff6cfd_2
         x_fa6ada7c4454a5edb44c1fdb210326e0_4
         x_b9372457e87d7a9ee5fcd30270687f72_6)
        @x7
        x_9a5b1193ace560ac30a1aa38ba9b7526_7))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_d5cc783ce222f5a8d9f4138f30567d3d @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)))
    :qid refinement_interpretation_Tm_refine_d5cc783ce222f5a8d9f4138f30567d3d))
  :named refinement_interpretation_Tm_refine_d5cc783ce222f5a8d9f4138f30567d3d))
; haseq for Tm_refine_d5cc783ce222f5a8d9f4138f30567d3d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(61,22-96,7); use=FStar.LexicographicOrdering.fst(61,22-96,7)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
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
       (Tm_refine_d5cc783ce222f5a8d9f4138f30567d3d @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
     (Valid
      (Prims.hasEq
       U_zero
       (Prims.squash
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t@tok @u0 @u1) @x2) @x6) @x3)
           @x7)
          @x8)
         (Prims.Mkdtuple2
          @u0
          @u1
          @x2
          (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x2 @u1 @u0 @x6)
          @x4
          @x9))))))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_d5cc783ce222f5a8d9f4138f30567d3d @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))))
    :qid haseqTm_refine_d5cc783ce222f5a8d9f4138f30567d3d))
  :named haseqTm_refine_d5cc783ce222f5a8d9f4138f30567d3d))
(declare-fun
 FStar.LexicographicOrdering.lex_t_wf_aux
 (Universe Universe Term Term Term Term Term Term Term Term Term Term Term)
 Term)













; x: a ->     acc_x: acc r_a x ->     wf_b: (x0: a{closure r_a x0 x} -> well_founded (r_b x0)) ->     y: b x ->     acc_y: acc (r_b x) y ->     t: x: a & b x ->     p_t: squash (lex_t r_a r_b t (| x, y |)) {acc_x << acc_x}   -> Tot (acc (lex_t r_a r_b) t)
(declare-fun Tm_arrow_89ef035e489186c52cc349cfb0cef30a (Universe Universe) Term)
; kinding_Tm_arrow_89ef035e489186c52cc349cfb0cef30a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(51,23-96,7); use=FStar.LexicographicOrdering.fst(51,25-96,7)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_89ef035e489186c52cc349cfb0cef30a @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_89ef035e489186c52cc349cfb0cef30a @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_89ef035e489186c52cc349cfb0cef30a))
  :named kinding_Tm_arrow_89ef035e489186c52cc349cfb0cef30a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(51,23-96,7); use=FStar.LexicographicOrdering.fst(51,25-96,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_89ef035e489186c52cc349cfb0cef30a @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_89ef035e489186c52cc349cfb0cef30a @u2 @u3)))
    :qid FStar.LexicographicOrdering_pre_typing_Tm_arrow_89ef035e489186c52cc349cfb0cef30a))
  :named FStar.LexicographicOrdering_pre_typing_Tm_arrow_89ef035e489186c52cc349cfb0cef30a))
; interpretation_Tm_arrow_89ef035e489186c52cc349cfb0cef30a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(51,23-96,7); use=FStar.LexicographicOrdering.fst(51,25-96,7)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_89ef035e489186c52cc349cfb0cef30a @u1 @u2))
     (and
      ;; def=FStar.LexicographicOrdering.fst(51,23-96,7); use=FStar.LexicographicOrdering.fst(51,25-96,7)
      (forall
        ((@x3 Term)
         (@x4 Term)
         (@x5 Term)
         (@x6 Term)
         (@x7 Term)
         (@x8 Term)
         (@x9 Term)
         (@x10 Term)
         (@x11 Term)
         (@x12 Term)
         (@x13 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x6 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x3 @u2 @x4 @u1))
          (HasType @x7 @x3)
          (HasType @x8 (FStar.WellFounded.acc @u1 @x3 @x5 @x7))
          (HasType @x9 (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u1 @x3 @x5 @x7 @u2 @x4 @x6))
          (HasType @x10 (ApplyTT @x4 @x7))
          (HasType @x11 (FStar.WellFounded.acc @u2 (ApplyTT @x4 @x7) (ApplyTT @x6 @x7) @x10))
          (HasType
           @x12
           (Prims.dtuple2 @u1 @u2 @x3 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4)))
          (HasType
           @x13
           (Tm_refine_d5cc783ce222f5a8d9f4138f30567d3d @u1 @u2 @x3 @x5 @x7 @x8 @x4 @x6 @x12 @x10)))
         (HasType
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7)
                @x8)
               @x9)
              @x10)
             @x11)
            @x12)
           @x13)
          (FStar.WellFounded.acc
           (U_max @u2 @u1)
           (Prims.dtuple2 @u1 @u2 @x3 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4))
           (FStar.LexicographicOrdering.lex_t @u1 @u2 @x3 @x4 @x5 @x6)
           @x12)))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7)
                @x8)
               @x9)
              @x10)
             @x11)
            @x12)
           @x13))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_89ef035e489186c52cc349cfb0cef30a.1))
      (IsTotFun @x0)
      ;; def=FStar.LexicographicOrdering.fst(51,23-96,7); use=FStar.LexicographicOrdering.fst(51,25-96,7)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_89ef035e489186c52cc349cfb0cef30a.2))
      ;; def=FStar.LexicographicOrdering.fst(51,23-96,7); use=FStar.LexicographicOrdering.fst(51,25-96,7)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_89ef035e489186c52cc349cfb0cef30a.3))
      ;; def=FStar.LexicographicOrdering.fst(51,23-96,7); use=FStar.LexicographicOrdering.fst(51,25-96,7)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_89ef035e489186c52cc349cfb0cef30a.4))
      ;; def=FStar.LexicographicOrdering.fst(51,23-96,7); use=FStar.LexicographicOrdering.fst(51,25-96,7)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x6 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x3 @u2 @x4 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_89ef035e489186c52cc349cfb0cef30a.5))
      ;; def=FStar.LexicographicOrdering.fst(51,23-96,7); use=FStar.LexicographicOrdering.fst(51,25-96,7)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x6 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x3 @u2 @x4 @u1))
          (HasType @x7 @x3))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_89ef035e489186c52cc349cfb0cef30a.6))
      ;; def=FStar.LexicographicOrdering.fst(51,23-96,7); use=FStar.LexicographicOrdering.fst(51,25-96,7)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x6 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x3 @u2 @x4 @u1))
          (HasType @x7 @x3)
          (HasType @x8 (FStar.WellFounded.acc @u1 @x3 @x5 @x7)))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_89ef035e489186c52cc349cfb0cef30a.7))
      ;; def=FStar.LexicographicOrdering.fst(51,23-96,7); use=FStar.LexicographicOrdering.fst(51,25-96,7)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x6 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x3 @u2 @x4 @u1))
          (HasType @x7 @x3)
          (HasType @x8 (FStar.WellFounded.acc @u1 @x3 @x5 @x7))
          (HasType @x9 (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u1 @x3 @x5 @x7 @u2 @x4 @x6)))
         (IsTotFun
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)
           @x9)))
        :pattern
         ((ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)
           @x9))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_89ef035e489186c52cc349cfb0cef30a.8))
      ;; def=FStar.LexicographicOrdering.fst(51,23-96,7); use=FStar.LexicographicOrdering.fst(51,25-96,7)
      (forall
        ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x6 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x3 @u2 @x4 @u1))
          (HasType @x7 @x3)
          (HasType @x8 (FStar.WellFounded.acc @u1 @x3 @x5 @x7))
          (HasType @x9 (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u1 @x3 @x5 @x7 @u2 @x4 @x6))
          (HasType @x10 (ApplyTT @x4 @x7)))
         (IsTotFun
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)
            @x9)
           @x10)))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)
            @x9)
           @x10))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_89ef035e489186c52cc349cfb0cef30a.9))
      ;; def=FStar.LexicographicOrdering.fst(51,23-96,7); use=FStar.LexicographicOrdering.fst(51,25-96,7)
      (forall
        ((@x3 Term)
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
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x6 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x3 @u2 @x4 @u1))
          (HasType @x7 @x3)
          (HasType @x8 (FStar.WellFounded.acc @u1 @x3 @x5 @x7))
          (HasType @x9 (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u1 @x3 @x5 @x7 @u2 @x4 @x6))
          (HasType @x10 (ApplyTT @x4 @x7))
          (HasType @x11 (FStar.WellFounded.acc @u2 (ApplyTT @x4 @x7) (ApplyTT @x6 @x7) @x10)))
         (IsTotFun
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)
             @x9)
            @x10)
           @x11)))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)
             @x9)
            @x10)
           @x11))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_89ef035e489186c52cc349cfb0cef30a.10))
      ;; def=FStar.LexicographicOrdering.fst(51,23-96,7); use=FStar.LexicographicOrdering.fst(51,25-96,7)
      (forall
        ((@x3 Term)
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
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x6 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x3 @u2 @x4 @u1))
          (HasType @x7 @x3)
          (HasType @x8 (FStar.WellFounded.acc @u1 @x3 @x5 @x7))
          (HasType @x9 (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u1 @x3 @x5 @x7 @u2 @x4 @x6))
          (HasType @x10 (ApplyTT @x4 @x7))
          (HasType @x11 (FStar.WellFounded.acc @u2 (ApplyTT @x4 @x7) (ApplyTT @x6 @x7) @x10))
          (HasType
           @x12
           (Prims.dtuple2 @u1 @u2 @x3 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4))))
         (IsTotFun
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)
              @x9)
             @x10)
            @x11)
           @x12)))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)
              @x9)
             @x10)
            @x11)
           @x12))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_89ef035e489186c52cc349cfb0cef30a.11))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_89ef035e489186c52cc349cfb0cef30a @u1 @u2)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_89ef035e489186c52cc349cfb0cef30a))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_89ef035e489186c52cc349cfb0cef30a))
(declare-fun FStar.LexicographicOrdering.lex_t_wf_aux@tok (Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
    (forall
      ((@x2 Term)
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
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t_wf_aux@tok @u0 @u1) @x2) @x3)
                @x4)
               @x5)
              @x6)
             @x7)
            @x8)
           @x9)
          @x10)
         @x11)
        @x12)
       (FStar.LexicographicOrdering.lex_t_wf_aux
        @u0
        @u1
        @x2
        @x3
        @x4
        @x5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t_wf_aux@tok @u0 @u1) @x2) @x3)
                 @x4)
                @x5)
               @x6)
              @x7)
             @x8)
            @x9)
           @x10)
          @x11)
         @x12))
      :pattern
       ((FStar.LexicographicOrdering.lex_t_wf_aux
         @u0
         @u1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12))
      :qid token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux.1))
    :pattern ((FStar.LexicographicOrdering.lex_t_wf_aux@tok @u0 @u1))
    :qid token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux))
  :named token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.LexicographicOrdering.lex_t_wf_aux@tok @u0 @u1)
     (Tm_arrow_89ef035e489186c52cc349cfb0cef30a @u0 @u1))
    :pattern ((FStar.LexicographicOrdering.lex_t_wf_aux@tok @u0 @u1))
    :qid function_token_typing_FStar.LexicographicOrdering.lex_t_wf_aux))
  :named function_token_typing_FStar.LexicographicOrdering.lex_t_wf_aux))


; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
  (forall
    ((@u0 Universe)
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
     (@x11 Term)
     (@x12 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (FStar.WellFounded.binrel @u0 @x2))
      (HasType @x5 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x2 @u1 @x3 @u0))
      (HasType @x6 @x2)
      (HasType @x7 (FStar.WellFounded.acc @u0 @x2 @x4 @x6))
      (HasType @x8 (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u0 @x2 @x4 @x6 @u1 @x3 @x5))
      (HasType @x9 (ApplyTT @x3 @x6))
      (HasType @x10 (FStar.WellFounded.acc @u1 (ApplyTT @x3 @x6) (ApplyTT @x5 @x6) @x9))
      (HasType
       @x11
       (Prims.dtuple2 @u0 @u1 @x2 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x2 @u1 @u0 @x3)))
      (HasType
       @x12
       (Tm_refine_d5cc783ce222f5a8d9f4138f30567d3d @u0 @u1 @x2 @x4 @x6 @x7 @x3 @x5 @x11 @x9)))
     (HasType
      (FStar.LexicographicOrdering.lex_t_wf_aux
       @u0
       @u1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12)
      (FStar.WellFounded.acc
       (U_max @u1 @u0)
       (Prims.dtuple2 @u0 @u1 @x2 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x2 @u1 @u0 @x3))
       (FStar.LexicographicOrdering.lex_t @u0 @u1 @x2 @x3 @x4 @x5)
       @x11)))
    :pattern
     ((FStar.LexicographicOrdering.lex_t_wf_aux
       @u0
       @u1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid typing_FStar.LexicographicOrdering.lex_t_wf_aux))
  :named typing_FStar.LexicographicOrdering.lex_t_wf_aux))
(declare-fun label_21 () Bool)
(declare-fun label_20 () Bool)
(declare-fun label_19 () Bool)
(declare-fun label_18 () Bool)
(declare-fun label_17 () Bool)
(declare-fun label_16 () Bool)
(declare-fun label_15 () Bool)
(declare-fun label_14 () Bool)
(declare-fun label_13 () Bool)
(declare-fun label_12 () Bool)
(declare-fun label_11 () Bool)
(declare-fun label_10 () Bool)
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_bf0b24cb0c56907bb40b51e5a6ce3254 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=FStar.LexicographicOrdering.fst(64,3-96,7)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_bf0b24cb0c56907bb40b51e5a6ce3254 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bf0b24cb0c56907bb40b51e5a6ce3254 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bf0b24cb0c56907bb40b51e5a6ce3254))
  :named refinement_kinding_Tm_refine_bf0b24cb0c56907bb40b51e5a6ce3254))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=FStar.LexicographicOrdering.fst(64,3-96,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bf0b24cb0c56907bb40b51e5a6ce3254 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Prims.fst(636,47-636,55); use=FStar.LexicographicOrdering.fst(64,3-96,7)
      (iff
       ;; def=Prims.fst(636,38-636,39); use=FStar.LexicographicOrdering.fst(64,3-96,7)
       (BoxBool_proj_0 @x1)
       ;; def=FStar.LexicographicOrdering.fst(65,7-65,16); use=FStar.LexicographicOrdering.fst(64,3-96,7)
       (Valid
        ;; def=FStar.LexicographicOrdering.fst(65,7-65,16); use=FStar.LexicographicOrdering.fst(64,3-96,7)
        (ApplyTT
         (ApplyTT x_fa6ada7c4454a5edb44c1fdb210326e0_4 @x2)
         x_b9372457e87d7a9ee5fcd30270687f72_6)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bf0b24cb0c56907bb40b51e5a6ce3254 @x2)))
    :qid refinement_interpretation_Tm_refine_bf0b24cb0c56907bb40b51e5a6ce3254))
  :named refinement_interpretation_Tm_refine_bf0b24cb0c56907bb40b51e5a6ce3254))
; haseq for Tm_refine_bf0b24cb0c56907bb40b51e5a6ce3254
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=FStar.LexicographicOrdering.fst(64,3-96,7)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bf0b24cb0c56907bb40b51e5a6ce3254 @x0)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bf0b24cb0c56907bb40b51e5a6ce3254 @x0))))
    :qid haseqTm_refine_bf0b24cb0c56907bb40b51e5a6ce3254))
  :named haseqTm_refine_bf0b24cb0c56907bb40b51e5a6ce3254))




; y: a -> _: squash (r_a y x) -> acc r_a y
(declare-fun Tm_arrow_0bdd495de578786f739e79fd576afff4 (Universe) Term)
; kinding_Tm_arrow_0bdd495de578786f739e79fd576afff4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(53,38-70,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_0bdd495de578786f739e79fd576afff4 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_0bdd495de578786f739e79fd576afff4 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_0bdd495de578786f739e79fd576afff4))
  :named kinding_Tm_arrow_0bdd495de578786f739e79fd576afff4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(53,38-70,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_0bdd495de578786f739e79fd576afff4 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_0bdd495de578786f739e79fd576afff4 @u2)))
    :qid FStar.LexicographicOrdering_pre_typing_Tm_arrow_0bdd495de578786f739e79fd576afff4))
  :named FStar.LexicographicOrdering_pre_typing_Tm_arrow_0bdd495de578786f739e79fd576afff4))
; interpretation_Tm_arrow_0bdd495de578786f739e79fd576afff4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(53,38-70,19)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0bdd495de578786f739e79fd576afff4 @u1))
     (and
      ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(53,38-70,19)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
          (HasType
           @x3
           (Prims.squash
            (ApplyTT
             (ApplyTT x_fa6ada7c4454a5edb44c1fdb210326e0_4 @x2)
             x_b9372457e87d7a9ee5fcd30270687f72_6))))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (FStar.WellFounded.acc
           @u1
           x_57ab93d61de8f4a5efd37cb481ff6cfd_2
           x_fa6ada7c4454a5edb44c1fdb210326e0_4
           @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_0bdd495de578786f739e79fd576afff4.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(53,38-70,19)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 x_57ab93d61de8f4a5efd37cb481ff6cfd_2) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_0bdd495de578786f739e79fd576afff4.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0bdd495de578786f739e79fd576afff4 @u1)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_0bdd495de578786f739e79fd576afff4))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_0bdd495de578786f739e79fd576afff4))











(declare-fun Tm_refine_5c740b1e751ed690d8bb75d72c6fd649 (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(61,22-96,7); use=FStar.LexicographicOrdering.fst(64,3-96,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_5c740b1e751ed690d8bb75d72c6fd649 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5c740b1e751ed690d8bb75d72c6fd649 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5c740b1e751ed690d8bb75d72c6fd649))
  :named refinement_kinding_Tm_refine_5c740b1e751ed690d8bb75d72c6fd649))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(61,22-96,7); use=FStar.LexicographicOrdering.fst(64,3-96,7)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5c740b1e751ed690d8bb75d72c6fd649 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Prims.squash
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.LexicographicOrdering.lex_t@tok @u2 @u3)
              x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
             x_6577a5386f1b9e4dbb7283e29c112df7_3)
            x_fa6ada7c4454a5edb44c1fdb210326e0_4)
           x_9795dddf21cc661908841f704a21e326_5)
          @x6)
         (Prims.Mkdtuple2
          @u2
          @u3
          x_57ab93d61de8f4a5efd37cb481ff6cfd_2
          (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u3 @u2)
          @x4
          @x7))))
      ;; def=FStar.LexicographicOrdering.fst(64,3-96,7); use=FStar.LexicographicOrdering.fst(64,3-96,7)
      ;; def=FStar.LexicographicOrdering.fst(64,3-96,7); use=FStar.LexicographicOrdering.fst(64,3-96,7)
      (Valid
       ;; def=FStar.LexicographicOrdering.fst(64,3-96,7); use=FStar.LexicographicOrdering.fst(64,3-96,7)
       (Prims.precedes
        @u2
        @u2
        (FStar.WellFounded.acc
         @u2
         x_57ab93d61de8f4a5efd37cb481ff6cfd_2
         x_fa6ada7c4454a5edb44c1fdb210326e0_4
         @x4)
        (FStar.WellFounded.acc
         @u2
         x_57ab93d61de8f4a5efd37cb481ff6cfd_2
         x_fa6ada7c4454a5edb44c1fdb210326e0_4
         x_b9372457e87d7a9ee5fcd30270687f72_6)
        (let ((@lb8 x_9a5b1193ace560ac30a1aa38ba9b7526_7))
         (ApplyTT (ApplyTT (FStar.WellFounded.AccIntro_@access_smaller @lb8) @x4) @x5))
        x_9a5b1193ace560ac30a1aa38ba9b7526_7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_5c740b1e751ed690d8bb75d72c6fd649 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_5c740b1e751ed690d8bb75d72c6fd649))
  :named refinement_interpretation_Tm_refine_5c740b1e751ed690d8bb75d72c6fd649))
; haseq for Tm_refine_5c740b1e751ed690d8bb75d72c6fd649
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(61,22-96,7); use=FStar.LexicographicOrdering.fst(64,3-96,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_5c740b1e751ed690d8bb75d72c6fd649 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid
      (Prims.hasEq
       U_zero
       (Prims.squash
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.LexicographicOrdering.lex_t@tok @u0 @u1)
              x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
             x_6577a5386f1b9e4dbb7283e29c112df7_3)
            x_fa6ada7c4454a5edb44c1fdb210326e0_4)
           x_9795dddf21cc661908841f704a21e326_5)
          @x4)
         (Prims.Mkdtuple2
          @u0
          @u1
          x_57ab93d61de8f4a5efd37cb481ff6cfd_2
          (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u1 @u0)
          @x2
          @x5))))))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_5c740b1e751ed690d8bb75d72c6fd649 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_5c740b1e751ed690d8bb75d72c6fd649))
  :named haseqTm_refine_5c740b1e751ed690d8bb75d72c6fd649))


; t: x: a & b x ->     p_t:       squash (lex_t r_a r_b t (| b, b |))         { (let FStar.WellFounded.AccIntro f = acc_x in             f b any_result) <<           acc_x }   -> Tot (acc (lex_t r_a r_b) t)
(declare-fun Tm_arrow_a7f15dd59b7f17b82c0f3f2043a7c653 (Universe Universe Term Term Term) Term)
; kinding_Tm_arrow_a7f15dd59b7f17b82c0f3f2043a7c653
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(60,24-96,7); use=FStar.LexicographicOrdering.fst(64,3-96,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_arrow_a7f15dd59b7f17b82c0f3f2043a7c653 @u0 @u1 @x2 @x3 @x4)
     (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType
       (Tm_arrow_a7f15dd59b7f17b82c0f3f2043a7c653 @u0 @u1 @x2 @x3 @x4)
       (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_a7f15dd59b7f17b82c0f3f2043a7c653))
  :named kinding_Tm_arrow_a7f15dd59b7f17b82c0f3f2043a7c653))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(60,24-96,7); use=FStar.LexicographicOrdering.fst(64,3-96,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a7f15dd59b7f17b82c0f3f2043a7c653 @u2 @u3 @x4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a7f15dd59b7f17b82c0f3f2043a7c653 @u2 @u3 @x4 @x5 @x6)))
    :qid FStar.LexicographicOrdering_pre_typing_Tm_arrow_a7f15dd59b7f17b82c0f3f2043a7c653))
  :named FStar.LexicographicOrdering_pre_typing_Tm_arrow_a7f15dd59b7f17b82c0f3f2043a7c653))
; interpretation_Tm_arrow_a7f15dd59b7f17b82c0f3f2043a7c653
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(60,24-96,7); use=FStar.LexicographicOrdering.fst(64,3-96,7)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a7f15dd59b7f17b82c0f3f2043a7c653 @u1 @u2 @x3 @x4 @x5))
     (and
      ;; def=FStar.LexicographicOrdering.fst(60,24-96,7); use=FStar.LexicographicOrdering.fst(64,3-96,7)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType
           @x6
           (Prims.dtuple2
            @u1
            @u2
            x_57ab93d61de8f4a5efd37cb481ff6cfd_2
            (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u2 @u1)))
          (HasType @x7 (Tm_refine_5c740b1e751ed690d8bb75d72c6fd649 @u1 @u2 @x3 @x4 @x6 @x5)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x6) @x7)
          (FStar.WellFounded.acc
           (U_max @u2 @u1)
           (Prims.dtuple2
            @u1
            @u2
            x_57ab93d61de8f4a5efd37cb481ff6cfd_2
            (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u2 @u1))
           (FStar.LexicographicOrdering.lex_t
            @u1
            @u2
            x_57ab93d61de8f4a5efd37cb481ff6cfd_2
            x_6577a5386f1b9e4dbb7283e29c112df7_3
            x_fa6ada7c4454a5edb44c1fdb210326e0_4
            x_9795dddf21cc661908841f704a21e326_5)
           @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_a7f15dd59b7f17b82c0f3f2043a7c653.1))
      (IsTotFun @x0)
      ;; def=FStar.LexicographicOrdering.fst(60,24-96,7); use=FStar.LexicographicOrdering.fst(64,3-96,7)
      (forall ((@x6 Term))
       (! (implies
         (HasType
          @x6
          (Prims.dtuple2
           @u1
           @u2
           x_57ab93d61de8f4a5efd37cb481ff6cfd_2
           (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u2 @u1)))
         (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_a7f15dd59b7f17b82c0f3f2043a7c653.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a7f15dd59b7f17b82c0f3f2043a7c653 @u1 @u2 @x3 @x4 @x5)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_a7f15dd59b7f17b82c0f3f2043a7c653))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_a7f15dd59b7f17b82c0f3f2043a7c653))












; y: x: a & b x -> _: squash (lex_t r_a r_b y (| b, b |)) -> acc (lex_t r_a r_b) y
(declare-fun Tm_arrow_094c0bec02f4ba159604d0addebbcaf1 (Universe Universe Term Term) Term)
; kinding_Tm_arrow_094c0bec02f4ba159604d0addebbcaf1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(67,6-67,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_094c0bec02f4ba159604d0addebbcaf1 @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_094c0bec02f4ba159604d0addebbcaf1 @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_094c0bec02f4ba159604d0addebbcaf1))
  :named kinding_Tm_arrow_094c0bec02f4ba159604d0addebbcaf1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(67,6-67,14)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_094c0bec02f4ba159604d0addebbcaf1 @u2 @u3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_094c0bec02f4ba159604d0addebbcaf1 @u2 @u3 @x4 @x5)))
    :qid FStar.LexicographicOrdering_pre_typing_Tm_arrow_094c0bec02f4ba159604d0addebbcaf1))
  :named FStar.LexicographicOrdering_pre_typing_Tm_arrow_094c0bec02f4ba159604d0addebbcaf1))
; interpretation_Tm_arrow_094c0bec02f4ba159604d0addebbcaf1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(67,6-67,14)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_094c0bec02f4ba159604d0addebbcaf1 @u1 @u2 @x3 @x4))
     (and
      ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(67,6-67,14)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType
           @x5
           (Prims.dtuple2
            @u1
            @u2
            x_57ab93d61de8f4a5efd37cb481ff6cfd_2
            (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u2 @u1)))
          (HasType
           @x6
           (Prims.squash
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.LexicographicOrdering.lex_t@tok @u1 @u2)
                  x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                 x_6577a5386f1b9e4dbb7283e29c112df7_3)
                x_fa6ada7c4454a5edb44c1fdb210326e0_4)
               x_9795dddf21cc661908841f704a21e326_5)
              @x5)
             (Prims.Mkdtuple2
              @u1
              @u2
              x_57ab93d61de8f4a5efd37cb481ff6cfd_2
              (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u2 @u1)
              @x3
              @x4)))))
         (HasType
          (ApplyTT (ApplyTT @x0 @x5) @x6)
          (FStar.WellFounded.acc
           (U_max @u2 @u1)
           (Prims.dtuple2
            @u1
            @u2
            x_57ab93d61de8f4a5efd37cb481ff6cfd_2
            (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u2 @u1))
           (FStar.LexicographicOrdering.lex_t
            @u1
            @u2
            x_57ab93d61de8f4a5efd37cb481ff6cfd_2
            x_6577a5386f1b9e4dbb7283e29c112df7_3
            x_fa6ada7c4454a5edb44c1fdb210326e0_4
            x_9795dddf21cc661908841f704a21e326_5)
           @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_094c0bec02f4ba159604d0addebbcaf1.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(67,6-67,14)
      (forall ((@x5 Term))
       (! (implies
         (HasType
          @x5
          (Prims.dtuple2
           @u1
           @u2
           x_57ab93d61de8f4a5efd37cb481ff6cfd_2
           (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u2 @u1)))
         (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_094c0bec02f4ba159604d0addebbcaf1.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_094c0bec02f4ba159604d0addebbcaf1 @u1 @u2 @x3 @x4)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_094c0bec02f4ba159604d0addebbcaf1))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_094c0bec02f4ba159604d0addebbcaf1))










; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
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
     (@x11 Term)
     (@x12 Term))
   (! (=
     (FStar.LexicographicOrdering.lex_t_wf_aux
      @u0
      @u1
      @x2
      @x3
      @x4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t_wf_aux@tok @u0 @u1) @x2) @x3)
              @x4)
             @x5)
            @x6)
           @x7)
          @x8)
         @x9)
        @x10)
       @x11)
      @x12))
    :pattern
     ((FStar.LexicographicOrdering.lex_t_wf_aux
       @u0
       @u1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid @kick_partial_app_fbd13f8ae488aef065398f394b8190dd))
  :named @kick_partial_app_fbd13f8ae488aef065398f394b8190dd))















(declare-fun
 Tm_refine_33fe251a84a79fc530e913b2c7d4fcbd
 (Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(76,76-94,42); use=FStar.LexicographicOrdering.fst(76,76-94,42)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_33fe251a84a79fc530e913b2c7d4fcbd @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_33fe251a84a79fc530e913b2c7d4fcbd @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_33fe251a84a79fc530e913b2c7d4fcbd))
  :named refinement_kinding_Tm_refine_33fe251a84a79fc530e913b2c7d4fcbd))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(76,76-94,42); use=FStar.LexicographicOrdering.fst(76,76-94,42)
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
     (HasTypeFuel @u0 @x1 (Tm_refine_33fe251a84a79fc530e913b2c7d4fcbd @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Prims.squash
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.LexicographicOrdering.lex_t@tok @u2 @u3)
              x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
             x_6577a5386f1b9e4dbb7283e29c112df7_3)
            x_fa6ada7c4454a5edb44c1fdb210326e0_4)
           x_9795dddf21cc661908841f704a21e326_5)
          @x8)
         (Prims.Mkdtuple2
          @u2
          @u3
          x_57ab93d61de8f4a5efd37cb481ff6cfd_2
          (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u3 @u2)
          x_b9372457e87d7a9ee5fcd30270687f72_6
          @x4))))
      ;; def=FStar.LexicographicOrdering.fst(79,9-94,42); use=FStar.LexicographicOrdering.fst(79,9-94,42)
      ;; def=FStar.LexicographicOrdering.fst(79,9-94,42); use=FStar.LexicographicOrdering.fst(79,9-94,42)
      (Valid
       ;; def=FStar.LexicographicOrdering.fst(79,9-94,42); use=FStar.LexicographicOrdering.fst(79,9-94,42)
       (Prims.precedes
        @u3
        @u3
        (FStar.WellFounded.acc
         @u3
         (ApplyTT x_6577a5386f1b9e4dbb7283e29c112df7_3 x_b9372457e87d7a9ee5fcd30270687f72_6)
         (ApplyTT x_9795dddf21cc661908841f704a21e326_5 x_b9372457e87d7a9ee5fcd30270687f72_6)
         @x4)
        (FStar.WellFounded.acc
         @u3
         (ApplyTT x_6577a5386f1b9e4dbb7283e29c112df7_3 x_b9372457e87d7a9ee5fcd30270687f72_6)
         (ApplyTT x_9795dddf21cc661908841f704a21e326_5 x_b9372457e87d7a9ee5fcd30270687f72_6)
         @x5)
        @x6
        @x7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_33fe251a84a79fc530e913b2c7d4fcbd @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_33fe251a84a79fc530e913b2c7d4fcbd))
  :named refinement_interpretation_Tm_refine_33fe251a84a79fc530e913b2c7d4fcbd))
; haseq for Tm_refine_33fe251a84a79fc530e913b2c7d4fcbd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(76,76-94,42); use=FStar.LexicographicOrdering.fst(76,76-94,42)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_33fe251a84a79fc530e913b2c7d4fcbd @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid
      (Prims.hasEq
       U_zero
       (Prims.squash
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.LexicographicOrdering.lex_t@tok @u0 @u1)
              x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
             x_6577a5386f1b9e4dbb7283e29c112df7_3)
            x_fa6ada7c4454a5edb44c1fdb210326e0_4)
           x_9795dddf21cc661908841f704a21e326_5)
          @x6)
         (Prims.Mkdtuple2
          @u0
          @u1
          x_57ab93d61de8f4a5efd37cb481ff6cfd_2
          (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u1 @u0)
          x_b9372457e87d7a9ee5fcd30270687f72_6
          @x2))))))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_33fe251a84a79fc530e913b2c7d4fcbd @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_33fe251a84a79fc530e913b2c7d4fcbd))
  :named haseqTm_refine_33fe251a84a79fc530e913b2c7d4fcbd))


; y: b x ->     acc_y: acc (r_b x) y ->     t: x: a & b x ->     p_t: squash (lex_t r_a r_b t (| x, y |)) {acc_y << acc_y}   -> Tot (acc (lex_t r_a r_b) t)
(declare-fun Tm_arrow_e6dbf916ced1079602a4fbfb080d855a (Universe Universe Term Term) Term)
; kinding_Tm_arrow_e6dbf916ced1079602a4fbfb080d855a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(76,32-94,42); use=FStar.LexicographicOrdering.fst(76,32-94,42)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_e6dbf916ced1079602a4fbfb080d855a @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType (Tm_arrow_e6dbf916ced1079602a4fbfb080d855a @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_e6dbf916ced1079602a4fbfb080d855a))
  :named kinding_Tm_arrow_e6dbf916ced1079602a4fbfb080d855a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(76,32-94,42); use=FStar.LexicographicOrdering.fst(76,32-94,42)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e6dbf916ced1079602a4fbfb080d855a @u2 @u3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e6dbf916ced1079602a4fbfb080d855a @u2 @u3 @x4 @x5)))
    :qid FStar.LexicographicOrdering_pre_typing_Tm_arrow_e6dbf916ced1079602a4fbfb080d855a))
  :named FStar.LexicographicOrdering_pre_typing_Tm_arrow_e6dbf916ced1079602a4fbfb080d855a))
; interpretation_Tm_arrow_e6dbf916ced1079602a4fbfb080d855a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(76,32-94,42); use=FStar.LexicographicOrdering.fst(76,32-94,42)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e6dbf916ced1079602a4fbfb080d855a @u1 @u2 @x3 @x4))
     (and
      ;; def=FStar.LexicographicOrdering.fst(76,32-94,42); use=FStar.LexicographicOrdering.fst(76,32-94,42)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType
           @x5
           (ApplyTT x_6577a5386f1b9e4dbb7283e29c112df7_3 x_b9372457e87d7a9ee5fcd30270687f72_6))
          (HasType
           @x6
           (FStar.WellFounded.acc
            @u1
            (ApplyTT x_6577a5386f1b9e4dbb7283e29c112df7_3 x_b9372457e87d7a9ee5fcd30270687f72_6)
            (ApplyTT x_9795dddf21cc661908841f704a21e326_5 x_b9372457e87d7a9ee5fcd30270687f72_6)
            @x5))
          (HasType
           @x7
           (Prims.dtuple2
            @u2
            @u1
            x_57ab93d61de8f4a5efd37cb481ff6cfd_2
            (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u1 @u2)))
          (HasType @x8 (Tm_refine_33fe251a84a79fc530e913b2c7d4fcbd @u2 @u1 @x5 @x3 @x6 @x4 @x7)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8)
          (FStar.WellFounded.acc
           (U_max @u1 @u2)
           (Prims.dtuple2
            @u2
            @u1
            x_57ab93d61de8f4a5efd37cb481ff6cfd_2
            (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u1 @u2))
           (FStar.LexicographicOrdering.lex_t
            @u2
            @u1
            x_57ab93d61de8f4a5efd37cb481ff6cfd_2
            x_6577a5386f1b9e4dbb7283e29c112df7_3
            x_fa6ada7c4454a5edb44c1fdb210326e0_4
            x_9795dddf21cc661908841f704a21e326_5)
           @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_e6dbf916ced1079602a4fbfb080d855a.1))
      (IsTotFun @x0)
      ;; def=FStar.LexicographicOrdering.fst(76,32-94,42); use=FStar.LexicographicOrdering.fst(76,32-94,42)
      (forall ((@x5 Term))
       (! (implies
         (HasType
          @x5
          (ApplyTT x_6577a5386f1b9e4dbb7283e29c112df7_3 x_b9372457e87d7a9ee5fcd30270687f72_6))
         (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_e6dbf916ced1079602a4fbfb080d855a.2))
      ;; def=FStar.LexicographicOrdering.fst(76,32-94,42); use=FStar.LexicographicOrdering.fst(76,32-94,42)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType
           @x5
           (ApplyTT x_6577a5386f1b9e4dbb7283e29c112df7_3 x_b9372457e87d7a9ee5fcd30270687f72_6))
          (HasType
           @x6
           (FStar.WellFounded.acc
            @u1
            (ApplyTT x_6577a5386f1b9e4dbb7283e29c112df7_3 x_b9372457e87d7a9ee5fcd30270687f72_6)
            (ApplyTT x_9795dddf21cc661908841f704a21e326_5 x_b9372457e87d7a9ee5fcd30270687f72_6)
            @x5)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_e6dbf916ced1079602a4fbfb080d855a.3))
      ;; def=FStar.LexicographicOrdering.fst(76,32-94,42); use=FStar.LexicographicOrdering.fst(76,32-94,42)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType
           @x5
           (ApplyTT x_6577a5386f1b9e4dbb7283e29c112df7_3 x_b9372457e87d7a9ee5fcd30270687f72_6))
          (HasType
           @x6
           (FStar.WellFounded.acc
            @u1
            (ApplyTT x_6577a5386f1b9e4dbb7283e29c112df7_3 x_b9372457e87d7a9ee5fcd30270687f72_6)
            (ApplyTT x_9795dddf21cc661908841f704a21e326_5 x_b9372457e87d7a9ee5fcd30270687f72_6)
            @x5))
          (HasType
           @x7
           (Prims.dtuple2
            @u2
            @u1
            x_57ab93d61de8f4a5efd37cb481ff6cfd_2
            (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u1 @u2))))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_e6dbf916ced1079602a4fbfb080d855a.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e6dbf916ced1079602a4fbfb080d855a @u1 @u2 @x3 @x4)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_e6dbf916ced1079602a4fbfb080d855a))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_e6dbf916ced1079602a4fbfb080d855a))
























































; y: b x -> _: squash (r_b x y y) -> acc (r_b x) y
(declare-fun Tm_arrow_d84d4e0854975967bbb082436eefaf4d (Term Universe) Term)
; kinding_Tm_arrow_d84d4e0854975967bbb082436eefaf4d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(94,17-94,25)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_d84d4e0854975967bbb082436eefaf4d @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_d84d4e0854975967bbb082436eefaf4d @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_d84d4e0854975967bbb082436eefaf4d))
  :named kinding_Tm_arrow_d84d4e0854975967bbb082436eefaf4d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(94,17-94,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_d84d4e0854975967bbb082436eefaf4d @x2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_d84d4e0854975967bbb082436eefaf4d @x2 @u3)))
    :qid FStar.LexicographicOrdering_pre_typing_Tm_arrow_d84d4e0854975967bbb082436eefaf4d))
  :named FStar.LexicographicOrdering_pre_typing_Tm_arrow_d84d4e0854975967bbb082436eefaf4d))
; interpretation_Tm_arrow_d84d4e0854975967bbb082436eefaf4d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(94,17-94,25)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d84d4e0854975967bbb082436eefaf4d @x1 @u2))
     (and
      ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(94,17-94,25)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType
           @x3
           (ApplyTT x_6577a5386f1b9e4dbb7283e29c112df7_3 x_b9372457e87d7a9ee5fcd30270687f72_6))
          (HasType
           @x4
           (Prims.squash
            (ApplyTT
             (ApplyTT
              (ApplyTT x_9795dddf21cc661908841f704a21e326_5 x_b9372457e87d7a9ee5fcd30270687f72_6)
              @x3)
             @x1))))
         (HasType
          (ApplyTT (ApplyTT @x0 @x3) @x4)
          (FStar.WellFounded.acc
           @u2
           (ApplyTT x_6577a5386f1b9e4dbb7283e29c112df7_3 x_b9372457e87d7a9ee5fcd30270687f72_6)
           (ApplyTT x_9795dddf21cc661908841f704a21e326_5 x_b9372457e87d7a9ee5fcd30270687f72_6)
           @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_d84d4e0854975967bbb082436eefaf4d.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(94,17-94,25)
      (forall ((@x3 Term))
       (! (implies
         (HasType
          @x3
          (ApplyTT x_6577a5386f1b9e4dbb7283e29c112df7_3 x_b9372457e87d7a9ee5fcd30270687f72_6))
         (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_d84d4e0854975967bbb082436eefaf4d.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d84d4e0854975967bbb082436eefaf4d @x1 @u2)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_d84d4e0854975967bbb082436eefaf4d))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_d84d4e0854975967bbb082436eefaf4d))





(declare-fun
 Tm_refine_e726d1bd8c2a64317df51757432b22ae
 (Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(76,76-94,42); use=FStar.LexicographicOrdering.fst(79,9-94,42)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_e726d1bd8c2a64317df51757432b22ae @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_e726d1bd8c2a64317df51757432b22ae @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e726d1bd8c2a64317df51757432b22ae))
  :named refinement_kinding_Tm_refine_e726d1bd8c2a64317df51757432b22ae))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(76,76-94,42); use=FStar.LexicographicOrdering.fst(79,9-94,42)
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
     (HasTypeFuel @u0 @x1 (Tm_refine_e726d1bd8c2a64317df51757432b22ae @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Prims.squash
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.LexicographicOrdering.lex_t@tok @u2 @u3)
              x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
             x_6577a5386f1b9e4dbb7283e29c112df7_3)
            x_fa6ada7c4454a5edb44c1fdb210326e0_4)
           x_9795dddf21cc661908841f704a21e326_5)
          @x8)
         (Prims.Mkdtuple2
          @u2
          @u3
          x_57ab93d61de8f4a5efd37cb481ff6cfd_2
          (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u3 @u2)
          x_b9372457e87d7a9ee5fcd30270687f72_6
          @x4))))
      ;; def=FStar.LexicographicOrdering.fst(79,9-94,42); use=FStar.LexicographicOrdering.fst(79,9-94,42)
      ;; def=FStar.LexicographicOrdering.fst(79,9-94,42); use=FStar.LexicographicOrdering.fst(79,9-94,42)
      (Valid
       ;; def=FStar.LexicographicOrdering.fst(79,9-94,42); use=FStar.LexicographicOrdering.fst(79,9-94,42)
       (Prims.precedes
        @u3
        @u3
        (FStar.WellFounded.acc
         @u3
         (ApplyTT x_6577a5386f1b9e4dbb7283e29c112df7_3 x_b9372457e87d7a9ee5fcd30270687f72_6)
         (ApplyTT x_9795dddf21cc661908841f704a21e326_5 x_b9372457e87d7a9ee5fcd30270687f72_6)
         @x4)
        (FStar.WellFounded.acc
         @u3
         (ApplyTT x_6577a5386f1b9e4dbb7283e29c112df7_3 x_b9372457e87d7a9ee5fcd30270687f72_6)
         (ApplyTT x_9795dddf21cc661908841f704a21e326_5 x_b9372457e87d7a9ee5fcd30270687f72_6)
         @x5)
        (let ((@lb9 @x7))
         (ApplyTT (ApplyTT (FStar.WellFounded.AccIntro_@access_smaller @lb9) @x4) @x6))
        @x7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e726d1bd8c2a64317df51757432b22ae @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_e726d1bd8c2a64317df51757432b22ae))
  :named refinement_interpretation_Tm_refine_e726d1bd8c2a64317df51757432b22ae))
; haseq for Tm_refine_e726d1bd8c2a64317df51757432b22ae
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(76,76-94,42); use=FStar.LexicographicOrdering.fst(79,9-94,42)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_e726d1bd8c2a64317df51757432b22ae @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid
      (Prims.hasEq
       U_zero
       (Prims.squash
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.LexicographicOrdering.lex_t@tok @u0 @u1)
              x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
             x_6577a5386f1b9e4dbb7283e29c112df7_3)
            x_fa6ada7c4454a5edb44c1fdb210326e0_4)
           x_9795dddf21cc661908841f704a21e326_5)
          @x6)
         (Prims.Mkdtuple2
          @u0
          @u1
          x_57ab93d61de8f4a5efd37cb481ff6cfd_2
          (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u1 @u0)
          x_b9372457e87d7a9ee5fcd30270687f72_6
          @x2))))))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_e726d1bd8c2a64317df51757432b22ae @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_e726d1bd8c2a64317df51757432b22ae))
  :named haseqTm_refine_e726d1bd8c2a64317df51757432b22ae))


; t: x: a & b x ->     p_t:       squash (lex_t r_a r_b t (| x, b |))         { (let FStar.WellFounded.AccIntro f = acc_y in             f b any_result) <<           acc_y }   -> Tot (acc (lex_t r_a r_b) t)
(declare-fun Tm_arrow_c23cbf6d89f7abd781cacac0909ca3d3 (Universe Universe Term Term Term Term) Term)
; kinding_Tm_arrow_c23cbf6d89f7abd781cacac0909ca3d3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(76,62-94,42); use=FStar.LexicographicOrdering.fst(79,9-94,42)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_c23cbf6d89f7abd781cacac0909ca3d3 @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType
       (Tm_arrow_c23cbf6d89f7abd781cacac0909ca3d3 @u0 @u1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_c23cbf6d89f7abd781cacac0909ca3d3))
  :named kinding_Tm_arrow_c23cbf6d89f7abd781cacac0909ca3d3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(76,62-94,42); use=FStar.LexicographicOrdering.fst(79,9-94,42)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c23cbf6d89f7abd781cacac0909ca3d3 @u2 @u3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_c23cbf6d89f7abd781cacac0909ca3d3 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid FStar.LexicographicOrdering_pre_typing_Tm_arrow_c23cbf6d89f7abd781cacac0909ca3d3))
  :named FStar.LexicographicOrdering_pre_typing_Tm_arrow_c23cbf6d89f7abd781cacac0909ca3d3))
; interpretation_Tm_arrow_c23cbf6d89f7abd781cacac0909ca3d3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(76,62-94,42); use=FStar.LexicographicOrdering.fst(79,9-94,42)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c23cbf6d89f7abd781cacac0909ca3d3 @u1 @u2 @x3 @x4 @x5 @x6))
     (and
      ;; def=FStar.LexicographicOrdering.fst(76,62-94,42); use=FStar.LexicographicOrdering.fst(79,9-94,42)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType
           @x7
           (Prims.dtuple2
            @u1
            @u2
            x_57ab93d61de8f4a5efd37cb481ff6cfd_2
            (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u2 @u1)))
          (HasType @x8 (Tm_refine_e726d1bd8c2a64317df51757432b22ae @u1 @u2 @x3 @x4 @x5 @x6 @x7)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x7) @x8)
          (FStar.WellFounded.acc
           (U_max @u2 @u1)
           (Prims.dtuple2
            @u1
            @u2
            x_57ab93d61de8f4a5efd37cb481ff6cfd_2
            (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u2 @u1))
           (FStar.LexicographicOrdering.lex_t
            @u1
            @u2
            x_57ab93d61de8f4a5efd37cb481ff6cfd_2
            x_6577a5386f1b9e4dbb7283e29c112df7_3
            x_fa6ada7c4454a5edb44c1fdb210326e0_4
            x_9795dddf21cc661908841f704a21e326_5)
           @x7)))
        :pattern ((ApplyTT (ApplyTT @x0 @x7) @x8))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_c23cbf6d89f7abd781cacac0909ca3d3.1))
      (IsTotFun @x0)
      ;; def=FStar.LexicographicOrdering.fst(76,62-94,42); use=FStar.LexicographicOrdering.fst(79,9-94,42)
      (forall ((@x7 Term))
       (! (implies
         (HasType
          @x7
          (Prims.dtuple2
           @u1
           @u2
           x_57ab93d61de8f4a5efd37cb481ff6cfd_2
           (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u2 @u1)))
         (IsTotFun (ApplyTT @x0 @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_c23cbf6d89f7abd781cacac0909ca3d3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c23cbf6d89f7abd781cacac0909ca3d3 @u1 @u2 @x3 @x4 @x5 @x6)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_c23cbf6d89f7abd781cacac0909ca3d3))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_c23cbf6d89f7abd781cacac0909ca3d3))












; y: x: a & b x -> _: squash (lex_t r_a r_b y (| x, b |)) -> acc (lex_t r_a r_b) y
(declare-fun Tm_arrow_8ff8d28bd59303e137e272133b549e24 (Universe Universe Term) Term)
; kinding_Tm_arrow_8ff8d28bd59303e137e272133b549e24
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(91,12-91,20)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_8ff8d28bd59303e137e272133b549e24 @u0 @u1 @x2) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_8ff8d28bd59303e137e272133b549e24 @u0 @u1 @x2) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_8ff8d28bd59303e137e272133b549e24))
  :named kinding_Tm_arrow_8ff8d28bd59303e137e272133b549e24))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(91,12-91,20)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_8ff8d28bd59303e137e272133b549e24 @u2 @u3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_8ff8d28bd59303e137e272133b549e24 @u2 @u3 @x4)))
    :qid FStar.LexicographicOrdering_pre_typing_Tm_arrow_8ff8d28bd59303e137e272133b549e24))
  :named FStar.LexicographicOrdering_pre_typing_Tm_arrow_8ff8d28bd59303e137e272133b549e24))
; interpretation_Tm_arrow_8ff8d28bd59303e137e272133b549e24
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(91,12-91,20)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8ff8d28bd59303e137e272133b549e24 @u1 @u2 @x3))
     (and
      ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(91,12-91,20)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType
           @x4
           (Prims.dtuple2
            @u1
            @u2
            x_57ab93d61de8f4a5efd37cb481ff6cfd_2
            (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u2 @u1)))
          (HasType
           @x5
           (Prims.squash
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.LexicographicOrdering.lex_t@tok @u1 @u2)
                  x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                 x_6577a5386f1b9e4dbb7283e29c112df7_3)
                x_fa6ada7c4454a5edb44c1fdb210326e0_4)
               x_9795dddf21cc661908841f704a21e326_5)
              @x4)
             (Prims.Mkdtuple2
              @u1
              @u2
              x_57ab93d61de8f4a5efd37cb481ff6cfd_2
              (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u2 @u1)
              x_b9372457e87d7a9ee5fcd30270687f72_6
              @x3)))))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (FStar.WellFounded.acc
           (U_max @u2 @u1)
           (Prims.dtuple2
            @u1
            @u2
            x_57ab93d61de8f4a5efd37cb481ff6cfd_2
            (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u2 @u1))
           (FStar.LexicographicOrdering.lex_t
            @u1
            @u2
            x_57ab93d61de8f4a5efd37cb481ff6cfd_2
            x_6577a5386f1b9e4dbb7283e29c112df7_3
            x_fa6ada7c4454a5edb44c1fdb210326e0_4
            x_9795dddf21cc661908841f704a21e326_5)
           @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_8ff8d28bd59303e137e272133b549e24.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(91,12-91,20)
      (forall ((@x4 Term))
       (! (implies
         (HasType
          @x4
          (Prims.dtuple2
           @u1
           @u2
           x_57ab93d61de8f4a5efd37cb481ff6cfd_2
           (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 @u2 @u1)))
         (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_8ff8d28bd59303e137e272133b549e24.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8ff8d28bd59303e137e272133b549e24 @u1 @u2 @x3)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_8ff8d28bd59303e137e272133b549e24))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_8ff8d28bd59303e137e272133b549e24))






















; Encoding query formula : forall (b: x: a & b x).
;   t == b ==>
;   (forall (b: a) (b: b b).
;       b == (| b, b |) ==>
;       (forall (any_result: b: Prims.bool{b <==> r_a b x})
;           (k: Prims.pure_post (FStar.WellFounded.acc (FStar.LexicographicOrdering.lex_t r_a r_b) t))
;         .
;           (forall (x: FStar.WellFounded.acc (FStar.LexicographicOrdering.lex_t r_a r_b) t).
;               {:pattern Prims.guard_free (k x)}
;               k x) ==>
;           (any_result == true ==>
;             r_a b x /\
;             (forall (any_result: Prims.unit) (return_val: Type).
;                 return_val == x: a & b x ==>
;                 (forall (return_val: FStar.WellFounded.binrel (x: a & b x)).
;                     return_val == FStar.LexicographicOrdering.lex_t r_a r_b ==>
;                     (forall (any_result: Prims.bool)
;                         (b: (y: a -> _: Prims.squash (r_a y x) -> FStar.WellFounded.acc r_a y)).
;                         acc_x == FStar.WellFounded.AccIntro b ==>
;                         (forall (b: Prims.squash (r_a b x))
;                             (any_result: FStar.WellFounded.acc r_a b).
;                             (let FStar.WellFounded.AccIntro f = acc_x in
;                               f b any_result) ==
;                             any_result ==>
;                             (forall (x0: a).
;                                 FStar.ReflexiveTransitiveClosure.closure r_a x0 b ==>
;                                 FStar.ReflexiveTransitiveClosure.closure r_a x0 x) /\
;                             (forall (any_result:
;                                 (x0: a{FStar.ReflexiveTransitiveClosure.closure r_a x0 x}
;                                     -> FStar.WellFounded.well_founded (r_b x0))).
;                                 wf_b == any_result ==>
;                                 FStar.ReflexiveTransitiveClosure.closure r_a b x /\
;                                 (forall (any_result: a).
;                                     b == any_result ==>
;                                     (forall (any_result: FStar.WellFounded.well_founded (r_b b))
;                                         (any_result: FStar.WellFounded.acc (r_b b) b).
;                                         wf_b b b == any_result ==>
;                                         (forall (any_result:
;                                             (
;                                                   t: x: a & b x ->
;                                                   p_t:
;                                                     Prims.squash (FStar.LexicographicOrdering.lex_t r_a
;                                                           r_b
;                                                           t
;                                                           (| b, b |))
;                                                       { (let FStar.WellFounded.AccIntro f = acc_x in
;                                                           f b any_result) <<
;                                                         acc_x }
;                                                 -> Prims.Tot
;                                                   (FStar.WellFounded.acc (FStar.LexicographicOrdering.lex_t
;                                                           r_a
;                                                           r_b)
;                                                       t))).
;                                             FStar.LexicographicOrdering.lex_t_wf_aux b
;                                               (let FStar.WellFounded.AccIntro f = acc_x in
;                                                 f b any_result)
;                                               wf_b
;                                               b
;                                               (wf_b b b) ==
;                                             any_result ==>
;                                             (forall (t: x: a & b x)
;                                                 (_:
;                                                 Prims.squash (FStar.LexicographicOrdering.lex_t r_a
;                                                       r_b
;                                                       t
;                                                       (| b, b |))).
;                                                 (* - Could not prove termination of this recursive call *)
;                                                 (let FStar.WellFounded.AccIntro f = acc_x in
;                                                   f b any_result) <<
;                                                 acc_x) /\
;                                             (forall (return_val:
;                                                 (
;                                                       y: x: a & b x ->
;                                                       _:
;                                                         Prims.squash (FStar.LexicographicOrdering.lex_t
;                                                               r_a
;                                                               r_b
;                                                               y
;                                                               (| b, b |))
;                                                     -> FStar.WellFounded.acc (FStar.LexicographicOrdering.lex_t
;                                                             r_a
;                                                             r_b)
;                                                         y)).
;                                                 return_val ==
;                                                 FStar.LexicographicOrdering.lex_t_wf_aux b
;                                                   (let FStar.WellFounded.AccIntro f = acc_x in
;                                                     f b any_result)
;                                                   wf_b
;                                                   b
;                                                   (wf_b b b) ==>
;                                                 FStar.LexicographicOrdering.lex_t_wf_aux b
;                                                   (let FStar.WellFounded.AccIntro f = acc_x in
;                                                     f b any_result)
;                                                   wf_b
;                                                   b
;                                                   (wf_b b b) ==
;                                                 return_val ==>
;                                                 (forall (any_result:
;                                                     FStar.WellFounded.acc (FStar.LexicographicOrdering.lex_t
;                                                           r_a
;                                                           r_b)
;                                                       (| b, b |)).
;                                                     FStar.WellFounded.AccIntro
;                                                     (FStar.LexicographicOrdering.lex_t_wf_aux b
;                                                         (let FStar.WellFounded.AccIntro f = acc_x in
;                                                           f b any_result)
;                                                         wf_b
;                                                         b
;                                                         (wf_b b b)) ==
;                                                     any_result ==>
;                                                     (| b, b |) == t))))))))))) /\
;           (~(any_result = true) ==>
;             (forall (b: Prims.bool).
;                 any_result == b ==>
;                 (b == x ==> b == x) /\
;                 (forall (any_result: Prims.prop).
;                     (b == x) /\ r_b x b y == any_result ==>
;                     b == x /\ r_b x b y /\
;                     (forall (pure_result: Prims.unit).
;                         b == x /\ r_b x b y ==>
;                         (forall (y: b x)
;                             (acc_y: FStar.WellFounded.acc (r_b x) y)
;                             (t: x: a & b x)
;                             (p_t:
;                             Prims.squash (FStar.LexicographicOrdering.lex_t r_a r_b t (| x, y |)))
;                             (lex_t_wf_aux_y:
;                             (
;                                   y: b x ->
;                                   acc_y: FStar.WellFounded.acc (r_b x) y ->
;                                   t: x: a & b x ->
;                                   p_t:
;                                     Prims.squash (FStar.LexicographicOrdering.lex_t r_a
;                                           r_b
;                                           t
;                                           (| x, y |)) {acc_y << acc_y}
;                                 -> Prims.Tot
;                                   (FStar.WellFounded.acc (FStar.LexicographicOrdering.lex_t r_a r_b)
;                                       t))).
;                             (* - Could not prove post-condition *)
;                             forall (b: x: a & b x).
;                               t == b ==>
;                               (forall (b: a) (b: b b).
;                                   b == (| b, b |) ==>
;                                   (forall (any_result: b: Prims.bool{b <==> r_a b x})
;                                       (k:
;                                       Prims.pure_post (FStar.WellFounded.acc (FStar.LexicographicOrdering.lex_t
;                                                 r_a
;                                                 r_b)
;                                             t)).
;                                       (forall (x:
;                                           FStar.WellFounded.acc (FStar.LexicographicOrdering.lex_t r_a
;                                                 r_b)
;                                             t).
;                                           {:pattern Prims.guard_free (k x)}
;                                           k x) ==>
;                                       (any_result == true ==>
;                                         r_a b x /\
;                                         (forall (any_result: Prims.unit) (return_val: Type).
;                                             return_val == x: a & b x ==>
;                                             (forall (return_val:
;                                                 FStar.WellFounded.binrel (x: a & b x)).
;                                                 return_val ==
;                                                 FStar.LexicographicOrdering.lex_t r_a r_b ==>
;                                                 (forall (any_result: Prims.bool)
;                                                     (b:
;                                                     (y: a -> _: Prims.squash (r_a y x)
;                                                         -> FStar.WellFounded.acc r_a y)).
;                                                     acc_x == FStar.WellFounded.AccIntro b ==>
;                                                     (forall (b: Prims.squash (r_a b x))
;                                                         (any_result: FStar.WellFounded.acc r_a b).
;                                                         (let FStar.WellFounded.AccIntro f = acc_x in
;                                                           f b any_result) ==
;                                                         any_result ==>
;                                                         (forall (x0: a).
;                                                             FStar.ReflexiveTransitiveClosure.closure
;                                                               r_a
;                                                               x0
;                                                               b ==>
;                                                             FStar.ReflexiveTransitiveClosure.closure
;                                                               r_a
;                                                               x0
;                                                               x) /\
;                                                         (forall (any_result:
;                                                             (
;                                                                   x0:
;                                                                     a
;                                                                       { FStar.ReflexiveTransitiveClosure.closure
;                                                                           r_a
;                                                                           x0
;                                                                           x }
;                                                                 -> FStar.WellFounded.well_founded (r_b
;                                                                         x0))).
;                                                             wf_b == any_result ==>
;                                                             FStar.ReflexiveTransitiveClosure.closure
;                                                               r_a
;                                                               b
;                                                               x /\
;                                                             (forall (any_result: a).
;                                                                 b == any_result ==>
;                                                                 (forall (any_result:
;                                                                     FStar.WellFounded.well_founded (r_b
;                                                                           b))
;                                                                     (any_result:
;                                                                     FStar.WellFounded.acc (r_b b) b)
;                                                                   .
;                                                                     wf_b b b == any_result ==>
;                                                                     (forall (any_result:
;                                                                         (
;                                                                               t: x: a & b x ->
;                                                                               p_t:
;                                                                                 Prims.squash (FStar.LexicographicOrdering.lex_t
;                                                                                       r_a
;                                                                                       r_b
;                                                                                       t
;                                                                                       (| b, b |))
;                                                                                   { (let
;                                                                                       FStar.WellFounded.AccIntro
;                                                                                         f =
;                                                                                         acc_x
;                                                                                       in
;                                                                                       f b any_result
;                                                                                     ) <<
;                                                                                     acc_x }
;                                                                             -> Prims.Tot
;                                                                               (FStar.WellFounded.acc
;                                                                                   (FStar.LexicographicOrdering.lex_t
;                                                                                       r_a
;                                                                                       r_b)
;                                                                                   t))).
;                                                                         FStar.LexicographicOrdering.lex_t_wf_aux
;                                                                           b
;                                                                           (let
;                                                                             FStar.WellFounded.AccIntro
;                                                                               f =
;                                                                               acc_x
;                                                                             in
;                                                                             f b any_result)
;                                                                           wf_b
;                                                                           b
;                                                                           (wf_b b b) ==
;                                                                         any_result ==>
;                                                                         (forall (t: x: a & b x)
;                                                                             (_:
;                                                                             Prims.squash (FStar.LexicographicOrdering.lex_t
;                                                                                   r_a
;                                                                                   r_b
;                                                                                   t
;                                                                                   (| b, b |))).
;                                                                             (* - Could not prove termination of this recursive call *)
;                                                                             (let
;                                                                               FStar.WellFounded.AccIntro
;                                                                                 f =
;                                                                                 acc_x
;                                                                               in
;                                                                               f b any_result) <<
;                                                                             acc_x) /\
;                                                                         (forall (return_val:
;                                                                             (
;                                                                                   y: x: a & b x ->
;                                                                                   _:
;                                                                                     Prims.squash (FStar.LexicographicOrdering.lex_t
;                                                                                           r_a
;                                                                                           r_b
;                                                                                           y
;                                                                                           (| b, b |)
;                                                                                       )
;                                                                                 -> FStar.WellFounded.acc
;                                                                                     (FStar.LexicographicOrdering.lex_t
;                                                                                         r_a
;                                                                                         r_b)
;                                                                                     y)).
;                                                                             return_val ==
;                                                                             FStar.LexicographicOrdering.lex_t_wf_aux
;                                                                               b
;                                                                               (let
;                                                                                 FStar.WellFounded.AccIntro
;                                                                                   f =
;                                                                                   acc_x
;                                                                                 in
;                                                                                 f b any_result)
;                                                                               wf_b
;                                                                               b
;                                                                               (wf_b b b) ==>
;                                                                             FStar.LexicographicOrdering.lex_t_wf_aux
;                                                                               b
;                                                                               (let
;                                                                                 FStar.WellFounded.AccIntro
;                                                                                   f =
;                                                                                   acc_x
;                                                                                 in
;                                                                                 f b any_result)
;                                                                               wf_b
;                                                                               b
;                                                                               (wf_b b b) ==
;                                                                             return_val ==>
;                                                                             (forall (any_result:
;                                                                                 FStar.WellFounded.acc
;                                                                                   (FStar.LexicographicOrdering.lex_t
;                                                                                       r_a
;                                                                                       r_b)
;                                                                                   (| b, b |)).
;                                                                                 FStar.WellFounded.AccIntro
;                                                                                 (FStar.LexicographicOrdering.lex_t_wf_aux
;                                                                                     b
;                                                                                     (let
;                                                                                       FStar.WellFounded.AccIntro
;                                                                                         f =
;                                                                                         acc_x
;                                                                                       in
;                                                                                       f b any_result
;                                                                                     )
;                                                                                     wf_b
;                                                                                     b
;                                                                                     (wf_b b b)) ==
;                                                                                 any_result ==>
;                                                                                 (| b, b |) == t)))))
;                                                         )))))) /\
;                                       (~(any_result = true) ==>
;                                         (forall (b: Prims.bool).
;                                             any_result == b ==>
;                                             b == x /\
;                                             r_b x b y /\
;                                             (forall (any_result: Prims.unit) (return_val: Type).
;                                                 return_val == x: a & b x ==>
;                                                 (forall (return_val:
;                                                     FStar.WellFounded.binrel (x: a & b x)).
;                                                     return_val ==
;                                                     FStar.LexicographicOrdering.lex_t r_a r_b ==>
;                                                     b == x /\
;                                                     (forall (any_result: b b).
;                                                         b == any_result ==>
;                                                         (forall (any_result: x: a & b x).
;                                                             (| x, b |) == any_result ==>
;                                                             b == x /\
;                                                             (forall (any_result: b b).
;                                                                 b == any_result ==>
;                                                                 b == x /\
;                                                                 (forall (any_result: Prims.bool)
;                                                                     (b:
;                                                                     (
;                                                                           y: b x ->
;                                                                           _:
;                                                                             Prims.squash (r_b x y y)
;                                                                         -> FStar.WellFounded.acc (r_b
;                                                                                 x)
;                                                                             y)).
;                                                                     acc_y ==
;                                                                     FStar.WellFounded.AccIntro b ==>
;                                                                     b == x /\
;                                                                     (forall (any_result: b b).
;                                                                         b == any_result ==>
;                                                                         (forall (b:
;                                                                             Prims.squash (r_b x b y))
;                                                                             (any_result:
;                                                                             FStar.WellFounded.acc (r_b
;                                                                                   x)
;                                                                               b).
;                                                                             (let
;                                                                               FStar.WellFounded.AccIntro
;                                                                                 f =
;                                                                                 acc_y
;                                                                               in
;                                                                               f b any_result) ==
;                                                                             any_result ==>
;                                                                             (forall (any_result:
;                                                                                 (
;                                                                                       t: x: a & b x ->
;                                                                                       p_t:
;                                                                                         Prims.squash
;                                                                                           (FStar.LexicographicOrdering.lex_t
;                                                                                               r_a
;                                                                                               r_b
;                                                                                               t
;                                                                                               (|
;                                                                                                 x,
;                                                                                                 b
;                                                                                               |))
;                                                                                           { (let
;                                                                                               FStar.WellFounded.AccIntro
;                                                                                                 f =
;                                                                                                 acc_y
;                                                                                               in
;                                                                                               f b
;                                                                                                 any_result
;                                                                                               ) <<
;                                                                                             acc_y }
;                                                                                     -> Prims.Tot
;                                                                                       (FStar.WellFounded.acc
;                                                                                           (FStar.LexicographicOrdering.lex_t
;                                                                                               r_a
;                                                                                               r_b)
;                                                                                           t))).
;                                                                                 lex_t_wf_aux_y b
;                                                                                   (let
;                                                                                     FStar.WellFounded.AccIntro
;                                                                                       f =
;                                                                                       acc_y
;                                                                                     in
;                                                                                     f b any_result) ==
;                                                                                 any_result ==>
;                                                                                 (forall (t:
;                                                                                     x: a & b x)
;                                                                                     (_:
;                                                                                     Prims.squash (FStar.LexicographicOrdering.lex_t
;                                                                                           r_a
;                                                                                           r_b
;                                                                                           t
;                                                                                           (| x, b |)
;                                                                                       )).
;                                                                                     (* - Could not prove termination of this recursive call *)
;                                                                                     (let
;                                                                                       FStar.WellFounded.AccIntro
;                                                                                         f =
;                                                                                         acc_y
;                                                                                       in
;                                                                                       f b any_result
;                                                                                     ) <<
;                                                                                     acc_y) /\
;                                                                                 (forall (return_val:
;                                                                                     (
;                                                                                           y:
;                                                                                             x: a &
;                                                                                             b x ->
;                                                                                           _:
;                                                                                             Prims.squash
;                                                                                               (FStar.LexicographicOrdering.lex_t
;                                                                                                   r_a
;                                                                                                   r_b
;                                                                                                   y
;                                                                                                   (|
;                                                                                                     x,
;                                                                                                     b
;                                                                                                   |)
;                                                                                               )
;                                                                                         -> FStar.WellFounded.acc
;                                                                                             (FStar.LexicographicOrdering.lex_t
;                                                                                                 r_a
;                                                                                                 r_b)
;                                                                                             y)).
;                                                                                     return_val ==
;                                                                                     lex_t_wf_aux_y b
;                                                                                       (let
;                                                                                         FStar.WellFounded.AccIntro
;                                                                                           f =
;                                                                                           acc_y
;                                                                                         in
;                                                                                         f b
;                                                                                           any_result
;                                                                                       ) ==>
;                                                                                     lex_t_wf_aux_y b
;                                                                                       (let
;                                                                                         FStar.WellFounded.AccIntro
;                                                                                           f =
;                                                                                           acc_y
;                                                                                         in
;                                                                                         f b
;                                                                                           any_result
;                                                                                       ) ==
;                                                                                     return_val ==>
;                                                                                     (forall (any_result:
;                                                                                         FStar.WellFounded.acc
;                                                                                           (FStar.LexicographicOrdering.lex_t
;                                                                                               r_a
;                                                                                               r_b)
;                                                                                           (| x, b |))
;                                                                                       .
;                                                                                         FStar.WellFounded.AccIntro
;                                                                                         (lex_t_wf_aux_y
;                                                                                             b
;                                                                                             (let
;                                                                                               FStar.WellFounded.AccIntro
;                                                                                                 f =
;                                                                                                 acc_y
;                                                                                               in
;                                                                                               f b
;                                                                                                 any_result
;                                                                                               )) ==
;                                                                                         any_result ==>
;                                                                                         (| x, b |) ==
;                                                                                         t)))))))))))
;                                         )))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lex_t_wf_aux’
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
   ;; def=Prims.fst(381,28-381,49); use=FStar.LexicographicOrdering.fst(64,3-96,7)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType
        @x0
        (Prims.dtuple2
         uu___2820
         uu___2819
         x_57ab93d61de8f4a5efd37cb481ff6cfd_2
         (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 uu___2819 uu___2820)))
       ;; def=FStar.LexicographicOrdering.fst(60,22-64,22); use=FStar.LexicographicOrdering.fst(64,8-64,26)
       (= x_0129562037785c88291f1878be3c3743_11 @x0))
      ;; def=Prims.fst(381,28-381,49); use=FStar.LexicographicOrdering.fst(64,3-96,7)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
         ;; def=Prims.fst(381,28-381,49); use=FStar.LexicographicOrdering.fst(64,3-96,7)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 (ApplyTT x_6577a5386f1b9e4dbb7283e29c112df7_3 @x1))
             ;; def=FStar.LexicographicOrdering.fst(64,8-64,22); use=FStar.LexicographicOrdering.fst(64,8-64,22)
             (=
              @x0
              (Prims.Mkdtuple2
               uu___2820
               uu___2819
               x_57ab93d61de8f4a5efd37cb481ff6cfd_2
               (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 uu___2819 uu___2820)
               @x1
               @x2)))
            ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(64,3-96,7)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 (Tm_refine_bf0b24cb0c56907bb40b51e5a6ce3254 @x1))
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType
                    @x4
                    (Prims.pure_post
                     (U_max uu___2819 uu___2820)
                     (FStar.WellFounded.acc
                      (U_max uu___2819 uu___2820)
                      (Prims.dtuple2
                       uu___2820
                       uu___2819
                       x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                       (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 uu___2819 uu___2820))
                      (FStar.LexicographicOrdering.lex_t
                       uu___2820
                       uu___2819
                       x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                       x_6577a5386f1b9e4dbb7283e29c112df7_3
                       x_fa6ada7c4454a5edb44c1fdb210326e0_4
                       x_9795dddf21cc661908841f704a21e326_5)
                      x_0129562037785c88291f1878be3c3743_11)))
                   ;; def=Prims.fst(368,29-368,90); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                   (forall ((@x5 Term))
                    (! ;; def=Prims.fst(368,86-368,89); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                     (Valid
                      ;; def=Prims.fst(368,86-368,89); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                      (ApplyTT @x4 @x5))
                     :pattern ((ApplyTT @x4 @x5))
                     :qid @query.5)))
                  ;; def=Prims.fst(355,2-355,39); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                  (and
                   (implies
                    ;; def=FStar.LexicographicOrdering.fst(65,7-65,16); use=FStar.LexicographicOrdering.fst(65,7-65,16)
                    (= @x3 (BoxBool true))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                    (and
                     ;; def=FStar.LexicographicOrdering.fst(66,15-66,24); use=FStar.LexicographicOrdering.fst(66,27-66,29)
                     (or
                      label_1
                      ;; def=FStar.LexicographicOrdering.fst(66,15-66,24); use=FStar.LexicographicOrdering.fst(66,27-66,29)
                      (Valid
                       ;; def=FStar.LexicographicOrdering.fst(66,15-66,24); use=FStar.LexicographicOrdering.fst(66,27-66,29)
                       (ApplyTT
                        (ApplyTT x_fa6ada7c4454a5edb44c1fdb210326e0_4 @x1)
                        x_b9372457e87d7a9ee5fcd30270687f72_6)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                     (forall ((@x5 Term))
                      (! (implies
                        (HasType @x5 Prims.unit)
                        ;; def=Prims.fst(322,2-322,58); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 (Tm_type (U_max uu___2819 uu___2820)))
                            ;; def=Prims.fst(322,26-322,41); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                            (=
                             @x6
                             (Prims.dtuple2
                              uu___2820
                              uu___2819
                              x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                              (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 uu___2819 uu___2820))))
                           ;; def=Prims.fst(322,2-322,58); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                           (forall ((@x7 Term))
                            (! (implies
                              (and
                               (HasType
                                @x7
                                (FStar.WellFounded.binrel
                                 (U_max uu___2819 uu___2820)
                                 (Prims.dtuple2
                                  uu___2820
                                  uu___2819
                                  x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                  (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 uu___2819 uu___2820))))
                               ;; def=Prims.fst(322,26-322,41); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                               (=
                                @x7
                                (FStar.LexicographicOrdering.lex_t
                                 uu___2820
                                 uu___2819
                                 x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                 x_6577a5386f1b9e4dbb7283e29c112df7_3
                                 x_fa6ada7c4454a5edb44c1fdb210326e0_4
                                 x_9795dddf21cc661908841f704a21e326_5)))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                              (forall ((@x8 Term))
                               (! (implies
                                 (HasType @x8 Prims.bool)
                                 ;; def=Prims.fst(381,28-381,49); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                                 (forall ((@x9 Term))
                                  (! (implies
                                    (and
                                     (HasType
                                      @x9
                                      (Tm_arrow_0bdd495de578786f739e79fd576afff4 uu___2820))
                                     ;; def=FStar.LexicographicOrdering.fst(56,22-70,21); use=FStar.LexicographicOrdering.fst(69,15-70,21)
                                     (=
                                      x_9a5b1193ace560ac30a1aa38ba9b7526_7
                                      (FStar.WellFounded.AccIntro
                                       uu___2820
                                       x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                       x_fa6ada7c4454a5edb44c1fdb210326e0_4
                                       x_b9372457e87d7a9ee5fcd30270687f72_6
                                       @x9)))
                                    ;; def=Prims.fst(381,28-381,49); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                                    (forall ((@x10 Term))
                                     (! (implies
                                       (HasType
                                        @x10
                                        (Prims.squash
                                         (ApplyTT
                                          (ApplyTT x_fa6ada7c4454a5edb44c1fdb210326e0_4 @x1)
                                          x_b9372457e87d7a9ee5fcd30270687f72_6)))
                                       ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                                       (forall ((@x11 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x11
                                            (FStar.WellFounded.acc
                                             uu___2820
                                             x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                             x_fa6ada7c4454a5edb44c1fdb210326e0_4
                                             @x1))
                                           ;; def=FStar.LexicographicOrdering.fst(56,22-70,35); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                                           (=
                                            (let ((@lb12 x_9a5b1193ace560ac30a1aa38ba9b7526_7))
                                             (ApplyTT
                                              (ApplyTT
                                               (FStar.WellFounded.AccIntro_@access_smaller @lb12)
                                               @x1)
                                              @x5))
                                            @x11))
                                          ;; def=Prims.fst(427,77-427,89); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                                          (and
                                           ;; def=FStar.LexicographicOrdering.fst(71,8-71,12); use=FStar.LexicographicOrdering.fst(71,8-71,12)
                                           (forall ((@x12 Term))
                                            (! (implies
                                              (and
                                               (HasType @x12 x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                               ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(71,8-71,12)
                                               (Valid
                                                ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(71,8-71,12)
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (FStar.ReflexiveTransitiveClosure.closure@tok
                                                     uu___2820)
                                                    x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                                   x_fa6ada7c4454a5edb44c1fdb210326e0_4)
                                                  @x12)
                                                 @x1)))
                                              ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(71,8-71,12)
                                              (or
                                               label_2
                                               ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(71,8-71,12)
                                               (Valid
                                                ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(71,8-71,12)
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (FStar.ReflexiveTransitiveClosure.closure@tok
                                                     uu___2820)
                                                    x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                                   x_fa6ada7c4454a5edb44c1fdb210326e0_4)
                                                  @x12)
                                                 x_b9372457e87d7a9ee5fcd30270687f72_6))))
                                             :qid @query.13))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                                           (forall ((@x12 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x12
                                                (Tm_arrow_104cb7f8694ac8006e556a9ce5849571
                                                 uu___2820
                                                 uu___2819))
                                               ;; def=FStar.LexicographicOrdering.fst(57,22-57,26); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                                               (= x_bec510ea6de61658a9367552e00fd57f_8 @x12))
                                              ;; def=Prims.fst(427,77-427,89); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                                              (and
                                               ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(73,14-73,17)
                                               (or
                                                label_3
                                                ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(73,14-73,17)
                                                (Valid
                                                 ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(73,14-73,17)
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (FStar.ReflexiveTransitiveClosure.closure@tok
                                                      uu___2820)
                                                     x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                                    x_fa6ada7c4454a5edb44c1fdb210326e0_4)
                                                   @x1)
                                                  x_b9372457e87d7a9ee5fcd30270687f72_6)))
                                               ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                                               (forall ((@x13 Term))
                                                (! (implies
                                                  (and
                                                   (HasType
                                                    @x13
                                                    x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                                   ;; def=FStar.LexicographicOrdering.fst(57,28-64,14); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                                                   (= @x1 @x13))
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                                                  (forall ((@x14 Term))
                                                   (! (implies
                                                     (HasType
                                                      @x14
                                                      (FStar.WellFounded.well_founded
                                                       uu___2819
                                                       (ApplyTT
                                                        x_6577a5386f1b9e4dbb7283e29c112df7_3
                                                        @x1)
                                                       (ApplyTT
                                                        x_9795dddf21cc661908841f704a21e326_5
                                                        @x1)))
                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                                                     (forall ((@x15 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType
                                                          @x15
                                                          (FStar.WellFounded.acc
                                                           uu___2819
                                                           (ApplyTT
                                                            x_6577a5386f1b9e4dbb7283e29c112df7_3
                                                            @x1)
                                                           (ApplyTT
                                                            x_9795dddf21cc661908841f704a21e326_5
                                                            @x1)
                                                           @x2))
                                                         ;; def=FStar.LexicographicOrdering.fst(59,22-73,22); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                                                         (=
                                                          (ApplyTT
                                                           (ApplyTT
                                                            x_bec510ea6de61658a9367552e00fd57f_8
                                                            @x1)
                                                           @x2)
                                                          @x15))
                                                        ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                                                        (forall ((@x16 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType
                                                             @x16
                                                             (Tm_arrow_a7f15dd59b7f17b82c0f3f2043a7c653
                                                              uu___2820
                                                              uu___2819
                                                              @x1
                                                              @x5
                                                              @x2))
                                                            ;; def=FStar.WellFounded.fst(37,11-38,63); use=FStar.LexicographicOrdering.fst(67,6-73,23)
                                                            (=
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (ApplyTT
                                                                 (ApplyTT
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (ApplyTT
                                                                     (ApplyTT
                                                                      (FStar.LexicographicOrdering.lex_t_wf_aux@tok
                                                                       uu___2820
                                                                       uu___2819)
                                                                      x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                                                     x_6577a5386f1b9e4dbb7283e29c112df7_3)
                                                                    x_fa6ada7c4454a5edb44c1fdb210326e0_4)
                                                                   x_9795dddf21cc661908841f704a21e326_5)
                                                                  @x1)
                                                                 (let
                                                                   ((@lb17
                                                                     x_9a5b1193ace560ac30a1aa38ba9b7526_7))
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (FStar.WellFounded.AccIntro_@access_smaller
                                                                     @lb17)
                                                                    @x1)
                                                                   @x5)))
                                                                x_bec510ea6de61658a9367552e00fd57f_8)
                                                               @x2)
                                                              (ApplyTT
                                                               (ApplyTT
                                                                x_bec510ea6de61658a9367552e00fd57f_8
                                                                @x1)
                                                               @x2))
                                                             @x16))
                                                           ;; def=Prims.fst(427,77-427,89); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                                                           (and
                                                            ;; def=FStar.LexicographicOrdering.fst(67,15-73,23); use=FStar.LexicographicOrdering.fst(67,15-73,23)
                                                            (forall ((@x17 Term) (@x18 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType
                                                                 @x17
                                                                 (Prims.dtuple2
                                                                  uu___2820
                                                                  uu___2819
                                                                  x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                  (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                   uu___2819
                                                                   uu___2820)))
                                                                (HasType
                                                                 @x18
                                                                 (Prims.squash
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (ApplyTT
                                                                     (ApplyTT
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (FStar.LexicographicOrdering.lex_t@tok
                                                                         uu___2820
                                                                         uu___2819)
                                                                        x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                                                       x_6577a5386f1b9e4dbb7283e29c112df7_3)
                                                                      x_fa6ada7c4454a5edb44c1fdb210326e0_4)
                                                                     x_9795dddf21cc661908841f704a21e326_5)
                                                                    @x17)
                                                                   (Prims.Mkdtuple2
                                                                    uu___2820
                                                                    uu___2819
                                                                    x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                    (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                     uu___2819
                                                                     uu___2820)
                                                                    @x1
                                                                    @x2)))))
                                                               ;; def=FStar.LexicographicOrdering.fst(64,3-96,7); use=FStar.LexicographicOrdering.fst(67,15-73,23)
                                                               (or
                                                                label_4
                                                                ;; def=FStar.LexicographicOrdering.fst(64,3-96,7); use=FStar.LexicographicOrdering.fst(67,15-73,23)
                                                                (Valid
                                                                 ;; def=FStar.LexicographicOrdering.fst(64,3-96,7); use=FStar.LexicographicOrdering.fst(67,15-73,23)
                                                                 (Prims.precedes
                                                                  uu___2820
                                                                  uu___2820
                                                                  (FStar.WellFounded.acc
                                                                   uu___2820
                                                                   x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                   x_fa6ada7c4454a5edb44c1fdb210326e0_4
                                                                   @x1)
                                                                  (FStar.WellFounded.acc
                                                                   uu___2820
                                                                   x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                   x_fa6ada7c4454a5edb44c1fdb210326e0_4
                                                                   x_b9372457e87d7a9ee5fcd30270687f72_6)
                                                                  (let
                                                                    ((@lb19
                                                                      x_9a5b1193ace560ac30a1aa38ba9b7526_7))
                                                                   (ApplyTT
                                                                    (ApplyTT
                                                                     (FStar.WellFounded.AccIntro_@access_smaller
                                                                      @lb19)
                                                                     @x1)
                                                                    @x5))
                                                                  x_9a5b1193ace560ac30a1aa38ba9b7526_7))))
                                                              :qid @query.19))
                                                            ;; def=Prims.fst(322,2-322,58); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                                                            (forall ((@x17 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType
                                                                 @x17
                                                                 (Tm_arrow_094c0bec02f4ba159604d0addebbcaf1
                                                                  uu___2820
                                                                  uu___2819
                                                                  @x1
                                                                  @x2))
                                                                ;; def=Prims.fst(322,26-322,41); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                                                                (=
                                                                 @x17
                                                                 (ApplyTT
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (ApplyTT
                                                                     (ApplyTT
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (ApplyTT
                                                                         (ApplyTT
                                                                          (FStar.LexicographicOrdering.lex_t_wf_aux@tok
                                                                           uu___2820
                                                                           uu___2819)
                                                                          x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                                                         x_6577a5386f1b9e4dbb7283e29c112df7_3)
                                                                        x_fa6ada7c4454a5edb44c1fdb210326e0_4)
                                                                       x_9795dddf21cc661908841f704a21e326_5)
                                                                      @x1)
                                                                     (let
                                                                       ((@lb18
                                                                         x_9a5b1193ace560ac30a1aa38ba9b7526_7))
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (FStar.WellFounded.AccIntro_@access_smaller
                                                                         @lb18)
                                                                        @x1)
                                                                       @x5)))
                                                                    x_bec510ea6de61658a9367552e00fd57f_8)
                                                                   @x2)
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    x_bec510ea6de61658a9367552e00fd57f_8
                                                                    @x1)
                                                                   @x2)))
                                                                ;; def=FStar.WellFounded.fst(38,15-38,29); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                                                                (=
                                                                 (ApplyTT
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (ApplyTT
                                                                     (ApplyTT
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (ApplyTT
                                                                         (ApplyTT
                                                                          (FStar.LexicographicOrdering.lex_t_wf_aux@tok
                                                                           uu___2820
                                                                           uu___2819)
                                                                          x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                                                         x_6577a5386f1b9e4dbb7283e29c112df7_3)
                                                                        x_fa6ada7c4454a5edb44c1fdb210326e0_4)
                                                                       x_9795dddf21cc661908841f704a21e326_5)
                                                                      @x1)
                                                                     (let
                                                                       ((@lb18
                                                                         x_9a5b1193ace560ac30a1aa38ba9b7526_7))
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (FStar.WellFounded.AccIntro_@access_smaller
                                                                         @lb18)
                                                                        @x1)
                                                                       @x5)))
                                                                    x_bec510ea6de61658a9367552e00fd57f_8)
                                                                   @x2)
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    x_bec510ea6de61658a9367552e00fd57f_8
                                                                    @x1)
                                                                   @x2))
                                                                 @x17))
                                                               ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                                                               (forall ((@x18 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType
                                                                    @x18
                                                                    (FStar.WellFounded.acc
                                                                     (U_max uu___2819 uu___2820)
                                                                     (Prims.dtuple2
                                                                      uu___2820
                                                                      uu___2819
                                                                      x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                      (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                       uu___2819
                                                                       uu___2820))
                                                                     (FStar.LexicographicOrdering.lex_t
                                                                      uu___2820
                                                                      uu___2819
                                                                      x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                      x_6577a5386f1b9e4dbb7283e29c112df7_3
                                                                      x_fa6ada7c4454a5edb44c1fdb210326e0_4
                                                                      x_9795dddf21cc661908841f704a21e326_5)
                                                                     (Prims.Mkdtuple2
                                                                      uu___2820
                                                                      uu___2819
                                                                      x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                      (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                       uu___2819
                                                                       uu___2820)
                                                                      @x1
                                                                      @x2)))
                                                                   ;; def=FStar.LexicographicOrdering.fst(62,8-73,23); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                                                                   (=
                                                                    (FStar.WellFounded.AccIntro
                                                                     (U_max uu___2819 uu___2820)
                                                                     (Prims.dtuple2
                                                                      uu___2820
                                                                      uu___2819
                                                                      x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                      (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                       uu___2819
                                                                       uu___2820))
                                                                     (FStar.LexicographicOrdering.lex_t
                                                                      uu___2820
                                                                      uu___2819
                                                                      x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                      x_6577a5386f1b9e4dbb7283e29c112df7_3
                                                                      x_fa6ada7c4454a5edb44c1fdb210326e0_4
                                                                      x_9795dddf21cc661908841f704a21e326_5)
                                                                     (Prims.Mkdtuple2
                                                                      uu___2820
                                                                      uu___2819
                                                                      x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                      (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                       uu___2819
                                                                       uu___2820)
                                                                      @x1
                                                                      @x2)
                                                                     (ApplyTT
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (ApplyTT
                                                                         (ApplyTT
                                                                          (ApplyTT
                                                                           (ApplyTT
                                                                            (ApplyTT
                                                                             (ApplyTT
                                                                              (FStar.LexicographicOrdering.lex_t_wf_aux@tok
                                                                               uu___2820
                                                                               uu___2819)
                                                                              x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                                                             x_6577a5386f1b9e4dbb7283e29c112df7_3)
                                                                            x_fa6ada7c4454a5edb44c1fdb210326e0_4)
                                                                           x_9795dddf21cc661908841f704a21e326_5)
                                                                          @x1)
                                                                         (let
                                                                           ((@lb19
                                                                             x_9a5b1193ace560ac30a1aa38ba9b7526_7))
                                                                          (ApplyTT
                                                                           (ApplyTT
                                                                            (FStar.WellFounded.AccIntro_@access_smaller
                                                                             @lb19)
                                                                            @x1)
                                                                           @x5)))
                                                                        x_bec510ea6de61658a9367552e00fd57f_8)
                                                                       @x2)
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        x_bec510ea6de61658a9367552e00fd57f_8
                                                                        @x1)
                                                                       @x2)))
                                                                    @x18))
                                                                  ;; def=FStar.LexicographicOrdering.fst(60,22-61,52); use=FStar.LexicographicOrdering.fst(67,6-73,23)
                                                                  (or
                                                                   label_5
                                                                   ;; def=FStar.LexicographicOrdering.fst(60,22-61,52); use=FStar.LexicographicOrdering.fst(67,6-73,23)
                                                                   (=
                                                                    (Prims.Mkdtuple2
                                                                     uu___2820
                                                                     uu___2819
                                                                     x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                     (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                      uu___2819
                                                                      uu___2820)
                                                                     @x1
                                                                     @x2)
                                                                    x_0129562037785c88291f1878be3c3743_11)))
                                                                 :qid @query.21)))
                                                              :qid @query.20))))
                                                          :qid @query.18)))
                                                       :qid @query.17)))
                                                    :qid @query.16)))
                                                 :qid @query.15))))
                                             :qid @query.14))))
                                         :qid @query.12)))
                                      :qid @query.11)))
                                   :qid @query.10)))
                                :qid @query.9)))
                             :qid @query.8)))
                          :qid @query.7)))
                       :qid @query.6))))
                   (implies
                    ;; def=Prims.fst(355,19-355,21); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                    (not
                     ;; def=FStar.LexicographicOrdering.fst(65,7-65,16); use=FStar.LexicographicOrdering.fst(65,7-65,16)
                     (= @x3 (BoxBool true)))
                    ;; def=Prims.fst(381,28-381,49); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 Prims.bool)
                        ;; def=FStar.LexicographicOrdering.fst(65,7-95,34); use=FStar.LexicographicOrdering.fst(65,7-95,34)
                        (= @x3 @x5))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                       (and
                        (implies
                         ;; def=FStar.LexicographicOrdering.fst(75,13-75,21); use=FStar.LexicographicOrdering.fst(75,13-75,21)
                         (= @x1 x_b9372457e87d7a9ee5fcd30270687f72_6)
                         ;; def=FStar.LexicographicOrdering.fst(55,22-64,14); use=FStar.LexicographicOrdering.fst(75,31-75,34)
                         (or
                          label_6
                          ;; def=FStar.LexicographicOrdering.fst(55,22-64,14); use=FStar.LexicographicOrdering.fst(75,31-75,34)
                          (= @x1 x_b9372457e87d7a9ee5fcd30270687f72_6)))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 Prims.prop)
                            ;; def=Prims.fst(620,13-620,14); use=FStar.LexicographicOrdering.fst(64,3-96,7)
                            (=
                             (Prims.l_and
                              (Prims.eq2
                               uu___2820
                               x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                               @x1
                               x_b9372457e87d7a9ee5fcd30270687f72_6)
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 x_9795dddf21cc661908841f704a21e326_5
                                 x_b9372457e87d7a9ee5fcd30270687f72_6)
                                @x2)
                               x_c114b77d9f3957eb5a8a408a950ab4e0_9))
                             @x6))
                           ;; def=Prims.fst(409,29-409,97); use=FStar.LexicographicOrdering.fst(75,6-75,12)
                           (and
                            ;; def=FStar.LexicographicOrdering.fst(75,13-75,21); use=FStar.LexicographicOrdering.fst(75,6-75,12)
                            (or
                             label_7
                             ;; def=FStar.LexicographicOrdering.fst(75,13-75,21); use=FStar.LexicographicOrdering.fst(75,6-75,12)
                             (= @x1 x_b9372457e87d7a9ee5fcd30270687f72_6))
                            ;; def=FStar.LexicographicOrdering.fst(75,25-75,36); use=FStar.LexicographicOrdering.fst(75,6-75,12)
                            (or
                             label_8
                             ;; def=FStar.LexicographicOrdering.fst(75,25-75,36); use=FStar.LexicographicOrdering.fst(75,6-75,12)
                             (Valid
                              ;; def=FStar.LexicographicOrdering.fst(75,25-75,36); use=FStar.LexicographicOrdering.fst(75,6-75,12)
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 x_9795dddf21cc661908841f704a21e326_5
                                 x_b9372457e87d7a9ee5fcd30270687f72_6)
                                @x2)
                               x_c114b77d9f3957eb5a8a408a950ab4e0_9)))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.LexicographicOrdering.fst(75,6-75,12)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Prims.unit)
                                ;; def=FStar.LexicographicOrdering.fst(75,13-75,21); use=FStar.LexicographicOrdering.fst(75,6-75,12)
                                (= @x1 x_b9372457e87d7a9ee5fcd30270687f72_6)
                                ;; def=FStar.LexicographicOrdering.fst(75,25-75,36); use=FStar.LexicographicOrdering.fst(75,6-75,12)
                                (Valid
                                 ;; def=FStar.LexicographicOrdering.fst(75,25-75,36); use=FStar.LexicographicOrdering.fst(75,6-75,12)
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    x_9795dddf21cc661908841f704a21e326_5
                                    x_b9372457e87d7a9ee5fcd30270687f72_6)
                                   @x2)
                                  x_c114b77d9f3957eb5a8a408a950ab4e0_9)))
                               ;; def=FStar.LexicographicOrdering.fst(75,37-95,34); use=FStar.LexicographicOrdering.fst(75,37-95,34)
                               (forall ((@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term) (@x12 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x8
                                    (ApplyTT
                                     x_6577a5386f1b9e4dbb7283e29c112df7_3
                                     x_b9372457e87d7a9ee5fcd30270687f72_6))
                                   (HasType
                                    @x9
                                    (FStar.WellFounded.acc
                                     uu___2819
                                     (ApplyTT
                                      x_6577a5386f1b9e4dbb7283e29c112df7_3
                                      x_b9372457e87d7a9ee5fcd30270687f72_6)
                                     (ApplyTT
                                      x_9795dddf21cc661908841f704a21e326_5
                                      x_b9372457e87d7a9ee5fcd30270687f72_6)
                                     @x8))
                                   (HasType
                                    @x10
                                    (Prims.dtuple2
                                     uu___2820
                                     uu___2819
                                     x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                     (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 uu___2819 uu___2820)))
                                   (HasType
                                    @x11
                                    (Prims.squash
                                     (ApplyTT
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (FStar.LexicographicOrdering.lex_t@tok
                                            uu___2820
                                            uu___2819)
                                           x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                          x_6577a5386f1b9e4dbb7283e29c112df7_3)
                                         x_fa6ada7c4454a5edb44c1fdb210326e0_4)
                                        x_9795dddf21cc661908841f704a21e326_5)
                                       @x10)
                                      (Prims.Mkdtuple2
                                       uu___2820
                                       uu___2819
                                       x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                       (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 uu___2819 uu___2820)
                                       x_b9372457e87d7a9ee5fcd30270687f72_6
                                       @x8))))
                                   (HasType
                                    @x12
                                    (Tm_arrow_e6dbf916ced1079602a4fbfb080d855a
                                     uu___2819
                                     uu___2820
                                     @x8
                                     @x9)))
                                  ;; def=Prims.fst(381,28-381,49); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                  (forall ((@x13 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x13
                                       (Prims.dtuple2
                                        uu___2820
                                        uu___2819
                                        x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                        (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3 uu___2819 uu___2820)))
                                      ;; def=FStar.LexicographicOrdering.fst(76,60-79,28); use=FStar.LexicographicOrdering.fst(79,14-79,32)
                                      (= @x10 @x13))
                                     ;; def=Prims.fst(381,28-381,49); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                     (forall ((@x14 Term))
                                      (! (implies
                                        (HasType @x14 x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                        ;; def=Prims.fst(381,28-381,49); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                        (forall ((@x15 Term))
                                         (! (implies
                                           (and
                                            (HasType
                                             @x15
                                             (ApplyTT x_6577a5386f1b9e4dbb7283e29c112df7_3 @x14))
                                            ;; def=FStar.LexicographicOrdering.fst(79,14-79,28); use=FStar.LexicographicOrdering.fst(79,14-79,28)
                                            (=
                                             @x13
                                             (Prims.Mkdtuple2
                                              uu___2820
                                              uu___2819
                                              x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                              (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                               uu___2819
                                               uu___2820)
                                              @x14
                                              @x15)))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                           (forall ((@x16 Term))
                                            (! (implies
                                              (HasType
                                               @x16
                                               (Tm_refine_bf0b24cb0c56907bb40b51e5a6ce3254 @x14))
                                              ;; def=FStar.LexicographicOrdering.fst(75,37-95,34); use=FStar.LexicographicOrdering.fst(75,37-95,34)
                                              (forall ((@x17 Term))
                                               (! (implies
                                                 (and
                                                  (HasType
                                                   @x17
                                                   (Prims.pure_post
                                                    (U_max uu___2819 uu___2820)
                                                    (FStar.WellFounded.acc
                                                     (U_max uu___2819 uu___2820)
                                                     (Prims.dtuple2
                                                      uu___2820
                                                      uu___2819
                                                      x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                      (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                       uu___2819
                                                       uu___2820))
                                                     (FStar.LexicographicOrdering.lex_t
                                                      uu___2820
                                                      uu___2819
                                                      x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                      x_6577a5386f1b9e4dbb7283e29c112df7_3
                                                      x_fa6ada7c4454a5edb44c1fdb210326e0_4
                                                      x_9795dddf21cc661908841f704a21e326_5)
                                                     @x10)))
                                                  ;; def=Prims.fst(368,29-368,90); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                  (forall ((@x18 Term))
                                                   (! ;; def=Prims.fst(368,86-368,89); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                    (Valid
                                                     ;; def=Prims.fst(368,86-368,89); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                     (ApplyTT @x17 @x18))
                                                    :pattern ((ApplyTT @x17 @x18))
                                                    :qid @query.31)))
                                                 ;; def=Prims.fst(355,2-355,39); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                 (and
                                                  (implies
                                                   ;; def=FStar.LexicographicOrdering.fst(80,13-80,22); use=FStar.LexicographicOrdering.fst(80,13-80,22)
                                                   (= @x16 (BoxBool true))
                                                   ;; def=Prims.fst(427,77-427,89); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                   (and
                                                    ;; def=FStar.LexicographicOrdering.fst(81,21-81,30); use=FStar.LexicographicOrdering.fst(81,33-81,35)
                                                    (or
                                                     label_9
                                                     ;; def=FStar.LexicographicOrdering.fst(81,21-81,30); use=FStar.LexicographicOrdering.fst(81,33-81,35)
                                                     (Valid
                                                      ;; def=FStar.LexicographicOrdering.fst(81,21-81,30); use=FStar.LexicographicOrdering.fst(81,33-81,35)
                                                      (ApplyTT
                                                       (ApplyTT
                                                        x_fa6ada7c4454a5edb44c1fdb210326e0_4
                                                        @x14)
                                                       x_b9372457e87d7a9ee5fcd30270687f72_6)))
                                                    ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                    (forall ((@x18 Term))
                                                     (! (implies
                                                       (HasType @x18 Prims.unit)
                                                       ;; def=Prims.fst(322,2-322,58); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                       (forall ((@x19 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType
                                                            @x19
                                                            (Tm_type (U_max uu___2819 uu___2820)))
                                                           ;; def=Prims.fst(322,26-322,41); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                           (=
                                                            @x19
                                                            (Prims.dtuple2
                                                             uu___2820
                                                             uu___2819
                                                             x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                             (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                              uu___2819
                                                              uu___2820))))
                                                          ;; def=Prims.fst(322,2-322,58); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                          (forall ((@x20 Term))
                                                           (! (implies
                                                             (and
                                                              (HasType
                                                               @x20
                                                               (FStar.WellFounded.binrel
                                                                (U_max uu___2819 uu___2820)
                                                                (Prims.dtuple2
                                                                 uu___2820
                                                                 uu___2819
                                                                 x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                 (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                  uu___2819
                                                                  uu___2820))))
                                                              ;; def=Prims.fst(322,26-322,41); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                              (=
                                                               @x20
                                                               (FStar.LexicographicOrdering.lex_t
                                                                uu___2820
                                                                uu___2819
                                                                x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                x_6577a5386f1b9e4dbb7283e29c112df7_3
                                                                x_fa6ada7c4454a5edb44c1fdb210326e0_4
                                                                x_9795dddf21cc661908841f704a21e326_5)))
                                                             ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                             (forall ((@x21 Term))
                                                              (! (implies
                                                                (HasType @x21 Prims.bool)
                                                                ;; def=Prims.fst(381,28-381,49); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                (forall ((@x22 Term))
                                                                 (! (implies
                                                                   (and
                                                                    (HasType
                                                                     @x22
                                                                     (Tm_arrow_0bdd495de578786f739e79fd576afff4
                                                                      uu___2820))
                                                                    ;; def=FStar.LexicographicOrdering.fst(56,22-85,27); use=FStar.LexicographicOrdering.fst(84,21-85,27)
                                                                    (=
                                                                     x_9a5b1193ace560ac30a1aa38ba9b7526_7
                                                                     (FStar.WellFounded.AccIntro
                                                                      uu___2820
                                                                      x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                      x_fa6ada7c4454a5edb44c1fdb210326e0_4
                                                                      x_b9372457e87d7a9ee5fcd30270687f72_6
                                                                      @x22)))
                                                                   ;; def=Prims.fst(381,28-381,49); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                   (forall ((@x23 Term))
                                                                    (! (implies
                                                                      (HasType
                                                                       @x23
                                                                       (Prims.squash
                                                                        (ApplyTT
                                                                         (ApplyTT
                                                                          x_fa6ada7c4454a5edb44c1fdb210326e0_4
                                                                          @x14)
                                                                         x_b9372457e87d7a9ee5fcd30270687f72_6)))
                                                                      ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                      (forall ((@x24 Term))
                                                                       (! (implies
                                                                         (and
                                                                          (HasType
                                                                           @x24
                                                                           (FStar.WellFounded.acc
                                                                            uu___2820
                                                                            x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                            x_fa6ada7c4454a5edb44c1fdb210326e0_4
                                                                            @x14))
                                                                          ;; def=FStar.LexicographicOrdering.fst(56,22-85,41); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                          (=
                                                                           (let
                                                                             ((@lb25
                                                                               x_9a5b1193ace560ac30a1aa38ba9b7526_7))
                                                                            (ApplyTT
                                                                             (ApplyTT
                                                                              (FStar.WellFounded.AccIntro_@access_smaller
                                                                               @lb25)
                                                                              @x14)
                                                                             @x18))
                                                                           @x24))
                                                                         ;; def=Prims.fst(427,77-427,89); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                         (and
                                                                          ;; def=FStar.LexicographicOrdering.fst(86,14-86,18); use=FStar.LexicographicOrdering.fst(86,14-86,18)
                                                                          (forall ((@x25 Term))
                                                                           (! (implies
                                                                             (and
                                                                              (HasType
                                                                               @x25
                                                                               x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                                                              ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(86,14-86,18)
                                                                              (Valid
                                                                               ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(86,14-86,18)
                                                                               (ApplyTT
                                                                                (ApplyTT
                                                                                 (ApplyTT
                                                                                  (ApplyTT
                                                                                   (FStar.ReflexiveTransitiveClosure.closure@tok
                                                                                    uu___2820)
                                                                                   x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                                                                  x_fa6ada7c4454a5edb44c1fdb210326e0_4)
                                                                                 @x25)
                                                                                @x14)))
                                                                             ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(86,14-86,18)
                                                                             (or
                                                                              label_10
                                                                              ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(86,14-86,18)
                                                                              (Valid
                                                                               ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(86,14-86,18)
                                                                               (ApplyTT
                                                                                (ApplyTT
                                                                                 (ApplyTT
                                                                                  (ApplyTT
                                                                                   (FStar.ReflexiveTransitiveClosure.closure@tok
                                                                                    uu___2820)
                                                                                   x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                                                                  x_fa6ada7c4454a5edb44c1fdb210326e0_4)
                                                                                 @x25)
                                                                                x_b9372457e87d7a9ee5fcd30270687f72_6))))
                                                                            :qid @query.39))
                                                                          ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                          (forall ((@x25 Term))
                                                                           (! (implies
                                                                             (and
                                                                              (HasType
                                                                               @x25
                                                                               (Tm_arrow_104cb7f8694ac8006e556a9ce5849571
                                                                                uu___2820
                                                                                uu___2819))
                                                                              ;; def=FStar.LexicographicOrdering.fst(57,22-57,26); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                              (=
                                                                               x_bec510ea6de61658a9367552e00fd57f_8
                                                                               @x25))
                                                                             ;; def=Prims.fst(427,77-427,89); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                             (and
                                                                              ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(88,20-88,23)
                                                                              (or
                                                                               label_11
                                                                               ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(88,20-88,23)
                                                                               (Valid
                                                                                ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(88,20-88,23)
                                                                                (ApplyTT
                                                                                 (ApplyTT
                                                                                  (ApplyTT
                                                                                   (ApplyTT
                                                                                    (FStar.ReflexiveTransitiveClosure.closure@tok
                                                                                     uu___2820)
                                                                                    x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                                                                   x_fa6ada7c4454a5edb44c1fdb210326e0_4)
                                                                                  @x14)
                                                                                 x_b9372457e87d7a9ee5fcd30270687f72_6)))
                                                                              ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                              (forall ((@x26 Term))
                                                                               (! (implies
                                                                                 (and
                                                                                  (HasType
                                                                                   @x26
                                                                                   x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                                                                  ;; def=FStar.LexicographicOrdering.fst(57,28-79,20); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                  (= @x14 @x26))
                                                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                 (forall
                                                                                   ((@x27 Term))
                                                                                  (! (implies
                                                                                    (HasType
                                                                                     @x27
                                                                                     (FStar.WellFounded.well_founded
                                                                                      uu___2819
                                                                                      (ApplyTT
                                                                                       x_6577a5386f1b9e4dbb7283e29c112df7_3
                                                                                       @x14)
                                                                                      (ApplyTT
                                                                                       x_9795dddf21cc661908841f704a21e326_5
                                                                                       @x14)))
                                                                                    ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                    (forall
                                                                                      ((@x28 Term))
                                                                                     (! (implies
                                                                                       (and
                                                                                        (HasType
                                                                                         @x28
                                                                                         (FStar.WellFounded.acc
                                                                                          uu___2819
                                                                                          (ApplyTT
                                                                                           x_6577a5386f1b9e4dbb7283e29c112df7_3
                                                                                           @x14)
                                                                                          (ApplyTT
                                                                                           x_9795dddf21cc661908841f704a21e326_5
                                                                                           @x14)
                                                                                          @x15))
                                                                                        ;; def=FStar.LexicographicOrdering.fst(59,22-88,28); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                        (=
                                                                                         (ApplyTT
                                                                                          (ApplyTT
                                                                                           x_bec510ea6de61658a9367552e00fd57f_8
                                                                                           @x14)
                                                                                          @x15)
                                                                                         @x28))
                                                                                       ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                       (forall
                                                                                         ((@x29 Term))
                                                                                        (! (implies
                                                                                          (and
                                                                                           (HasType
                                                                                            @x29
                                                                                            (Tm_arrow_a7f15dd59b7f17b82c0f3f2043a7c653
                                                                                             uu___2820
                                                                                             uu___2819
                                                                                             @x14
                                                                                             @x18
                                                                                             @x15))
                                                                                           ;; def=FStar.WellFounded.fst(37,11-38,63); use=FStar.LexicographicOrdering.fst(82,12-88,29)
                                                                                           (=
                                                                                            (ApplyTT
                                                                                             (ApplyTT
                                                                                              (ApplyTT
                                                                                               (ApplyTT
                                                                                                (ApplyTT
                                                                                                 (ApplyTT
                                                                                                  (ApplyTT
                                                                                                   (ApplyTT
                                                                                                    (ApplyTT
                                                                                                     (FStar.LexicographicOrdering.lex_t_wf_aux@tok
                                                                                                      uu___2820
                                                                                                      uu___2819)
                                                                                                     x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                                                                                    x_6577a5386f1b9e4dbb7283e29c112df7_3)
                                                                                                   x_fa6ada7c4454a5edb44c1fdb210326e0_4)
                                                                                                  x_9795dddf21cc661908841f704a21e326_5)
                                                                                                 @x14)
                                                                                                (let
                                                                                                  ((@lb30
                                                                                                    x_9a5b1193ace560ac30a1aa38ba9b7526_7))
                                                                                                 (ApplyTT
                                                                                                  (ApplyTT
                                                                                                   (FStar.WellFounded.AccIntro_@access_smaller
                                                                                                    @lb30)
                                                                                                   @x14)
                                                                                                  @x18)))
                                                                                               x_bec510ea6de61658a9367552e00fd57f_8)
                                                                                              @x15)
                                                                                             (ApplyTT
                                                                                              (ApplyTT
                                                                                               x_bec510ea6de61658a9367552e00fd57f_8
                                                                                               @x14)
                                                                                              @x15))
                                                                                            @x29))
                                                                                          ;; def=Prims.fst(427,77-427,89); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                          (and
                                                                                           ;; def=FStar.LexicographicOrdering.fst(82,21-88,29); use=FStar.LexicographicOrdering.fst(82,21-88,29)
                                                                                           (forall
                                                                                             ((@x30
                                                                                               Term)
                                                                                              (@x31
                                                                                               Term))
                                                                                            (! (implies
                                                                                              (and
                                                                                               (HasType
                                                                                                @x30
                                                                                                (Prims.dtuple2
                                                                                                 uu___2820
                                                                                                 uu___2819
                                                                                                 x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                                                 (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                                                  uu___2819
                                                                                                  uu___2820)))
                                                                                               (HasType
                                                                                                @x31
                                                                                                (Prims.squash
                                                                                                 (ApplyTT
                                                                                                  (ApplyTT
                                                                                                   (ApplyTT
                                                                                                    (ApplyTT
                                                                                                     (ApplyTT
                                                                                                      (ApplyTT
                                                                                                       (FStar.LexicographicOrdering.lex_t@tok
                                                                                                        uu___2820
                                                                                                        uu___2819)
                                                                                                       x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                                                                                      x_6577a5386f1b9e4dbb7283e29c112df7_3)
                                                                                                     x_fa6ada7c4454a5edb44c1fdb210326e0_4)
                                                                                                    x_9795dddf21cc661908841f704a21e326_5)
                                                                                                   @x30)
                                                                                                  (Prims.Mkdtuple2
                                                                                                   uu___2820
                                                                                                   uu___2819
                                                                                                   x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                                                   (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                                                    uu___2819
                                                                                                    uu___2820)
                                                                                                   @x14
                                                                                                   @x15)))))
                                                                                              ;; def=FStar.LexicographicOrdering.fst(64,3-96,7); use=FStar.LexicographicOrdering.fst(82,21-88,29)
                                                                                              (or
                                                                                               label_12
                                                                                               ;; def=FStar.LexicographicOrdering.fst(64,3-96,7); use=FStar.LexicographicOrdering.fst(82,21-88,29)
                                                                                               (Valid
                                                                                                ;; def=FStar.LexicographicOrdering.fst(64,3-96,7); use=FStar.LexicographicOrdering.fst(82,21-88,29)
                                                                                                (Prims.precedes
                                                                                                 uu___2820
                                                                                                 uu___2820
                                                                                                 (FStar.WellFounded.acc
                                                                                                  uu___2820
                                                                                                  x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                                                  x_fa6ada7c4454a5edb44c1fdb210326e0_4
                                                                                                  @x14)
                                                                                                 (FStar.WellFounded.acc
                                                                                                  uu___2820
                                                                                                  x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                                                  x_fa6ada7c4454a5edb44c1fdb210326e0_4
                                                                                                  x_b9372457e87d7a9ee5fcd30270687f72_6)
                                                                                                 (let
                                                                                                   ((@lb32
                                                                                                     x_9a5b1193ace560ac30a1aa38ba9b7526_7))
                                                                                                  (ApplyTT
                                                                                                   (ApplyTT
                                                                                                    (FStar.WellFounded.AccIntro_@access_smaller
                                                                                                     @lb32)
                                                                                                    @x14)
                                                                                                   @x18))
                                                                                                 x_9a5b1193ace560ac30a1aa38ba9b7526_7))))
                                                                                             :qid
                                                                                              @query.45))
                                                                                           ;; def=Prims.fst(322,2-322,58); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                           (forall
                                                                                             ((@x30
                                                                                               Term))
                                                                                            (! (implies
                                                                                              (and
                                                                                               (HasType
                                                                                                @x30
                                                                                                (Tm_arrow_094c0bec02f4ba159604d0addebbcaf1
                                                                                                 uu___2820
                                                                                                 uu___2819
                                                                                                 @x14
                                                                                                 @x15))
                                                                                               ;; def=Prims.fst(322,26-322,41); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                               (=
                                                                                                @x30
                                                                                                (ApplyTT
                                                                                                 (ApplyTT
                                                                                                  (ApplyTT
                                                                                                   (ApplyTT
                                                                                                    (ApplyTT
                                                                                                     (ApplyTT
                                                                                                      (ApplyTT
                                                                                                       (ApplyTT
                                                                                                        (ApplyTT
                                                                                                         (FStar.LexicographicOrdering.lex_t_wf_aux@tok
                                                                                                          uu___2820
                                                                                                          uu___2819)
                                                                                                         x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                                                                                        x_6577a5386f1b9e4dbb7283e29c112df7_3)
                                                                                                       x_fa6ada7c4454a5edb44c1fdb210326e0_4)
                                                                                                      x_9795dddf21cc661908841f704a21e326_5)
                                                                                                     @x14)
                                                                                                    (let
                                                                                                      ((@lb31
                                                                                                        x_9a5b1193ace560ac30a1aa38ba9b7526_7))
                                                                                                     (ApplyTT
                                                                                                      (ApplyTT
                                                                                                       (FStar.WellFounded.AccIntro_@access_smaller
                                                                                                        @lb31)
                                                                                                       @x14)
                                                                                                      @x18)))
                                                                                                   x_bec510ea6de61658a9367552e00fd57f_8)
                                                                                                  @x15)
                                                                                                 (ApplyTT
                                                                                                  (ApplyTT
                                                                                                   x_bec510ea6de61658a9367552e00fd57f_8
                                                                                                   @x14)
                                                                                                  @x15)))
                                                                                               ;; def=FStar.WellFounded.fst(38,15-38,29); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                               (=
                                                                                                (ApplyTT
                                                                                                 (ApplyTT
                                                                                                  (ApplyTT
                                                                                                   (ApplyTT
                                                                                                    (ApplyTT
                                                                                                     (ApplyTT
                                                                                                      (ApplyTT
                                                                                                       (ApplyTT
                                                                                                        (ApplyTT
                                                                                                         (FStar.LexicographicOrdering.lex_t_wf_aux@tok
                                                                                                          uu___2820
                                                                                                          uu___2819)
                                                                                                         x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                                                                                        x_6577a5386f1b9e4dbb7283e29c112df7_3)
                                                                                                       x_fa6ada7c4454a5edb44c1fdb210326e0_4)
                                                                                                      x_9795dddf21cc661908841f704a21e326_5)
                                                                                                     @x14)
                                                                                                    (let
                                                                                                      ((@lb31
                                                                                                        x_9a5b1193ace560ac30a1aa38ba9b7526_7))
                                                                                                     (ApplyTT
                                                                                                      (ApplyTT
                                                                                                       (FStar.WellFounded.AccIntro_@access_smaller
                                                                                                        @lb31)
                                                                                                       @x14)
                                                                                                      @x18)))
                                                                                                   x_bec510ea6de61658a9367552e00fd57f_8)
                                                                                                  @x15)
                                                                                                 (ApplyTT
                                                                                                  (ApplyTT
                                                                                                   x_bec510ea6de61658a9367552e00fd57f_8
                                                                                                   @x14)
                                                                                                  @x15))
                                                                                                @x30))
                                                                                              ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                              (forall
                                                                                                ((@x31
                                                                                                  Term))
                                                                                               (! (implies
                                                                                                 (and
                                                                                                  (HasType
                                                                                                   @x31
                                                                                                   (FStar.WellFounded.acc
                                                                                                    (U_max
                                                                                                     uu___2819
                                                                                                     uu___2820)
                                                                                                    (Prims.dtuple2
                                                                                                     uu___2820
                                                                                                     uu___2819
                                                                                                     x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                                                     (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                                                      uu___2819
                                                                                                      uu___2820))
                                                                                                    (FStar.LexicographicOrdering.lex_t
                                                                                                     uu___2820
                                                                                                     uu___2819
                                                                                                     x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                                                     x_6577a5386f1b9e4dbb7283e29c112df7_3
                                                                                                     x_fa6ada7c4454a5edb44c1fdb210326e0_4
                                                                                                     x_9795dddf21cc661908841f704a21e326_5)
                                                                                                    (Prims.Mkdtuple2
                                                                                                     uu___2820
                                                                                                     uu___2819
                                                                                                     x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                                                     (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                                                      uu___2819
                                                                                                      uu___2820)
                                                                                                     @x14
                                                                                                     @x15)))
                                                                                                  ;; def=FStar.LexicographicOrdering.fst(77,14-88,29); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                                  (=
                                                                                                   (FStar.WellFounded.AccIntro
                                                                                                    (U_max
                                                                                                     uu___2819
                                                                                                     uu___2820)
                                                                                                    (Prims.dtuple2
                                                                                                     uu___2820
                                                                                                     uu___2819
                                                                                                     x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                                                     (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                                                      uu___2819
                                                                                                      uu___2820))
                                                                                                    (FStar.LexicographicOrdering.lex_t
                                                                                                     uu___2820
                                                                                                     uu___2819
                                                                                                     x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                                                     x_6577a5386f1b9e4dbb7283e29c112df7_3
                                                                                                     x_fa6ada7c4454a5edb44c1fdb210326e0_4
                                                                                                     x_9795dddf21cc661908841f704a21e326_5)
                                                                                                    (Prims.Mkdtuple2
                                                                                                     uu___2820
                                                                                                     uu___2819
                                                                                                     x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                                                     (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                                                      uu___2819
                                                                                                      uu___2820)
                                                                                                     @x14
                                                                                                     @x15)
                                                                                                    (ApplyTT
                                                                                                     (ApplyTT
                                                                                                      (ApplyTT
                                                                                                       (ApplyTT
                                                                                                        (ApplyTT
                                                                                                         (ApplyTT
                                                                                                          (ApplyTT
                                                                                                           (ApplyTT
                                                                                                            (ApplyTT
                                                                                                             (FStar.LexicographicOrdering.lex_t_wf_aux@tok
                                                                                                              uu___2820
                                                                                                              uu___2819)
                                                                                                             x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                                                                                            x_6577a5386f1b9e4dbb7283e29c112df7_3)
                                                                                                           x_fa6ada7c4454a5edb44c1fdb210326e0_4)
                                                                                                          x_9795dddf21cc661908841f704a21e326_5)
                                                                                                         @x14)
                                                                                                        (let
                                                                                                          ((@lb32
                                                                                                            x_9a5b1193ace560ac30a1aa38ba9b7526_7))
                                                                                                         (ApplyTT
                                                                                                          (ApplyTT
                                                                                                           (FStar.WellFounded.AccIntro_@access_smaller
                                                                                                            @lb32)
                                                                                                           @x14)
                                                                                                          @x18)))
                                                                                                       x_bec510ea6de61658a9367552e00fd57f_8)
                                                                                                      @x15)
                                                                                                     (ApplyTT
                                                                                                      (ApplyTT
                                                                                                       x_bec510ea6de61658a9367552e00fd57f_8
                                                                                                       @x14)
                                                                                                      @x15)))
                                                                                                   @x31))
                                                                                                 ;; def=FStar.LexicographicOrdering.fst(61,42-76,61); use=FStar.LexicographicOrdering.fst(82,12-88,29)
                                                                                                 (or
                                                                                                  label_13
                                                                                                  ;; def=FStar.LexicographicOrdering.fst(61,42-76,61); use=FStar.LexicographicOrdering.fst(82,12-88,29)
                                                                                                  (=
                                                                                                   (Prims.Mkdtuple2
                                                                                                    uu___2820
                                                                                                    uu___2819
                                                                                                    x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                                                    (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                                                     uu___2819
                                                                                                     uu___2820)
                                                                                                    @x14
                                                                                                    @x15)
                                                                                                   @x10)))
                                                                                                :qid
                                                                                                 @query.47)))
                                                                                             :qid
                                                                                              @query.46))))
                                                                                         :qid
                                                                                          @query.44)))
                                                                                      :qid @query.43)))
                                                                                   :qid @query.42)))
                                                                                :qid @query.41))))
                                                                            :qid @query.40))))
                                                                        :qid @query.38)))
                                                                     :qid @query.37)))
                                                                  :qid @query.36)))
                                                               :qid @query.35)))
                                                            :qid @query.34)))
                                                         :qid @query.33)))
                                                      :qid @query.32))))
                                                  (implies
                                                   ;; def=Prims.fst(355,19-355,21); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                   (not
                                                    ;; def=FStar.LexicographicOrdering.fst(80,13-80,22); use=FStar.LexicographicOrdering.fst(80,13-80,22)
                                                    (= @x16 (BoxBool true)))
                                                   ;; def=Prims.fst(381,28-381,49); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                   (forall ((@x18 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x18 Prims.bool)
                                                       ;; def=FStar.LexicographicOrdering.fst(80,13-94,42); use=FStar.LexicographicOrdering.fst(80,13-94,42)
                                                       (= @x16 @x18))
                                                      ;; def=Prims.fst(427,77-427,89); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                      (and
                                                       ;; def=FStar.LexicographicOrdering.fst(55,22-79,20); use=FStar.LexicographicOrdering.fst(90,27-90,30)
                                                       (or
                                                        label_14
                                                        ;; def=FStar.LexicographicOrdering.fst(55,22-79,20); use=FStar.LexicographicOrdering.fst(90,27-90,30)
                                                        (= @x14 x_b9372457e87d7a9ee5fcd30270687f72_6))
                                                       ;; def=FStar.LexicographicOrdering.fst(90,21-90,32); use=FStar.LexicographicOrdering.fst(90,35-90,37)
                                                       (or
                                                        label_15
                                                        ;; def=FStar.LexicographicOrdering.fst(90,21-90,32); use=FStar.LexicographicOrdering.fst(90,35-90,37)
                                                        (Valid
                                                         ;; def=FStar.LexicographicOrdering.fst(90,21-90,32); use=FStar.LexicographicOrdering.fst(90,35-90,37)
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (ApplyTT
                                                            x_9795dddf21cc661908841f704a21e326_5
                                                            x_b9372457e87d7a9ee5fcd30270687f72_6)
                                                           @x15)
                                                          @x8)))
                                                       ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                       (forall ((@x19 Term))
                                                        (! (implies
                                                          (HasType @x19 Prims.unit)
                                                          ;; def=Prims.fst(322,2-322,58); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                          (forall ((@x20 Term))
                                                           (! (implies
                                                             (and
                                                              (HasType
                                                               @x20
                                                               (Tm_type (U_max uu___2819 uu___2820)))
                                                              ;; def=Prims.fst(322,26-322,41); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                              (=
                                                               @x20
                                                               (Prims.dtuple2
                                                                uu___2820
                                                                uu___2819
                                                                x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                 uu___2819
                                                                 uu___2820))))
                                                             ;; def=Prims.fst(322,2-322,58); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                             (forall ((@x21 Term))
                                                              (! (implies
                                                                (and
                                                                 (HasType
                                                                  @x21
                                                                  (FStar.WellFounded.binrel
                                                                   (U_max uu___2819 uu___2820)
                                                                   (Prims.dtuple2
                                                                    uu___2820
                                                                    uu___2819
                                                                    x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                    (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                     uu___2819
                                                                     uu___2820))))
                                                                 ;; def=Prims.fst(322,26-322,41); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                 (=
                                                                  @x21
                                                                  (FStar.LexicographicOrdering.lex_t
                                                                   uu___2820
                                                                   uu___2819
                                                                   x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                   x_6577a5386f1b9e4dbb7283e29c112df7_3
                                                                   x_fa6ada7c4454a5edb44c1fdb210326e0_4
                                                                   x_9795dddf21cc661908841f704a21e326_5)))
                                                                ;; def=Prims.fst(427,77-427,89); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                (and
                                                                 ;; def=FStar.LexicographicOrdering.fst(55,22-79,20); use=FStar.LexicographicOrdering.fst(92,14-92,17)
                                                                 (or
                                                                  label_16
                                                                  ;; def=FStar.LexicographicOrdering.fst(55,22-79,20); use=FStar.LexicographicOrdering.fst(92,14-92,17)
                                                                  (=
                                                                   @x14
                                                                   x_b9372457e87d7a9ee5fcd30270687f72_6))
                                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                 (forall ((@x22 Term))
                                                                  (! (implies
                                                                    (and
                                                                     (HasType
                                                                      @x22
                                                                      (ApplyTT
                                                                       x_6577a5386f1b9e4dbb7283e29c112df7_3
                                                                       @x14))
                                                                     ;; def=Prims.fst(472,25-472,27); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                     (= @x15 @x22))
                                                                    ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                    (forall ((@x23 Term))
                                                                     (! (implies
                                                                       (and
                                                                        (HasType
                                                                         @x23
                                                                         (Prims.dtuple2
                                                                          uu___2820
                                                                          uu___2819
                                                                          x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                          (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                           uu___2819
                                                                           uu___2820)))
                                                                        ;; def=FStar.WellFounded.fst(37,41-37,42); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                        (=
                                                                         (Prims.Mkdtuple2
                                                                          uu___2820
                                                                          uu___2819
                                                                          x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                          (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                           uu___2819
                                                                           uu___2820)
                                                                          x_b9372457e87d7a9ee5fcd30270687f72_6
                                                                          @x15)
                                                                         @x23))
                                                                       ;; def=Prims.fst(427,77-427,89); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                       (and
                                                                        ;; def=FStar.LexicographicOrdering.fst(55,22-79,20); use=FStar.LexicographicOrdering.fst(92,14-92,17)
                                                                        (or
                                                                         label_17
                                                                         ;; def=FStar.LexicographicOrdering.fst(55,22-79,20); use=FStar.LexicographicOrdering.fst(92,14-92,17)
                                                                         (=
                                                                          @x14
                                                                          x_b9372457e87d7a9ee5fcd30270687f72_6))
                                                                        ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                        (forall ((@x24 Term))
                                                                         (! (implies
                                                                           (and
                                                                            (HasType
                                                                             @x24
                                                                             (ApplyTT
                                                                              x_6577a5386f1b9e4dbb7283e29c112df7_3
                                                                              @x14))
                                                                            ;; def=FStar.LexicographicOrdering.fst(76,30-79,25); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                            (= @x15 @x24))
                                                                           ;; def=Prims.fst(427,77-427,89); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                           (and
                                                                            ;; def=FStar.LexicographicOrdering.fst(55,22-79,20); use=FStar.LexicographicOrdering.fst(92,14-92,17)
                                                                            (or
                                                                             label_18
                                                                             ;; def=FStar.LexicographicOrdering.fst(55,22-79,20); use=FStar.LexicographicOrdering.fst(93,14-94,41)
                                                                             (=
                                                                              @x14
                                                                              x_b9372457e87d7a9ee5fcd30270687f72_6))
                                                                            ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                            (forall ((@x25 Term))
                                                                             (! (implies
                                                                               (HasType
                                                                                @x25
                                                                                Prims.bool)
                                                                               ;; def=Prims.fst(381,28-381,49); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                               (forall ((@x26 Term))
                                                                                (! (implies
                                                                                  (and
                                                                                   (HasType
                                                                                    @x26
                                                                                    (Tm_arrow_d84d4e0854975967bbb082436eefaf4d
                                                                                     @x8
                                                                                     uu___2819))
                                                                                   ;; def=FStar.LexicographicOrdering.fst(76,38-94,27); use=FStar.LexicographicOrdering.fst(93,21-94,27)
                                                                                   (=
                                                                                    @x9
                                                                                    (FStar.WellFounded.AccIntro
                                                                                     uu___2819
                                                                                     (ApplyTT
                                                                                      x_6577a5386f1b9e4dbb7283e29c112df7_3
                                                                                      x_b9372457e87d7a9ee5fcd30270687f72_6)
                                                                                     (ApplyTT
                                                                                      x_9795dddf21cc661908841f704a21e326_5
                                                                                      x_b9372457e87d7a9ee5fcd30270687f72_6)
                                                                                     @x8
                                                                                     @x26)))
                                                                                  ;; def=Prims.fst(427,77-427,89); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                  (and
                                                                                   ;; def=FStar.LexicographicOrdering.fst(55,22-79,20); use=FStar.LexicographicOrdering.fst(94,33-94,36)
                                                                                   (or
                                                                                    label_19
                                                                                    ;; def=FStar.LexicographicOrdering.fst(55,22-79,20); use=FStar.LexicographicOrdering.fst(94,33-94,36)
                                                                                    (=
                                                                                     @x14
                                                                                     x_b9372457e87d7a9ee5fcd30270687f72_6))
                                                                                   ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                   (forall
                                                                                     ((@x27 Term))
                                                                                    (! (implies
                                                                                      (and
                                                                                       (HasType
                                                                                        @x27
                                                                                        (ApplyTT
                                                                                         x_6577a5386f1b9e4dbb7283e29c112df7_3
                                                                                         @x14))
                                                                                       ;; def=FStar.WellFounded.fst(38,31-38,32); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                       (= @x15 @x27))
                                                                                      ;; def=Prims.fst(381,28-381,49); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                      (forall
                                                                                        ((@x28 Term))
                                                                                       (! (implies
                                                                                         (HasType
                                                                                          @x28
                                                                                          (Prims.squash
                                                                                           (ApplyTT
                                                                                            (ApplyTT
                                                                                             (ApplyTT
                                                                                              x_9795dddf21cc661908841f704a21e326_5
                                                                                              x_b9372457e87d7a9ee5fcd30270687f72_6)
                                                                                             @x15)
                                                                                            @x8)))
                                                                                         ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                         (forall
                                                                                           ((@x29
                                                                                             Term))
                                                                                          (! (implies
                                                                                            (and
                                                                                             (HasType
                                                                                              @x29
                                                                                              (FStar.WellFounded.acc
                                                                                               uu___2819
                                                                                               (ApplyTT
                                                                                                x_6577a5386f1b9e4dbb7283e29c112df7_3
                                                                                                x_b9372457e87d7a9ee5fcd30270687f72_6)
                                                                                               (ApplyTT
                                                                                                x_9795dddf21cc661908841f704a21e326_5
                                                                                                x_b9372457e87d7a9ee5fcd30270687f72_6)
                                                                                               @x15))
                                                                                             ;; def=FStar.LexicographicOrdering.fst(76,38-94,41); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                             (=
                                                                                              (let
                                                                                                ((@lb30
                                                                                                  @x9))
                                                                                               (ApplyTT
                                                                                                (ApplyTT
                                                                                                 (FStar.WellFounded.AccIntro_@access_smaller
                                                                                                  @lb30)
                                                                                                 @x15)
                                                                                                @x19))
                                                                                              @x29))
                                                                                            ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                            (forall
                                                                                              ((@x30
                                                                                                Term))
                                                                                             (! (implies
                                                                                               (and
                                                                                                (HasType
                                                                                                 @x30
                                                                                                 (Tm_arrow_c23cbf6d89f7abd781cacac0909ca3d3
                                                                                                  uu___2820
                                                                                                  uu___2819
                                                                                                  @x15
                                                                                                  @x8
                                                                                                  @x19
                                                                                                  @x9))
                                                                                                ;; def=FStar.WellFounded.fst(37,11-38,63); use=FStar.LexicographicOrdering.fst(91,12-94,42)
                                                                                                (=
                                                                                                 (ApplyTT
                                                                                                  (ApplyTT
                                                                                                   @x12
                                                                                                   @x15)
                                                                                                  (let
                                                                                                    ((@lb31
                                                                                                      @x9))
                                                                                                   (ApplyTT
                                                                                                    (ApplyTT
                                                                                                     (FStar.WellFounded.AccIntro_@access_smaller
                                                                                                      @lb31)
                                                                                                     @x15)
                                                                                                    @x19)))
                                                                                                 @x30))
                                                                                               ;; def=Prims.fst(427,77-427,89); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                               (and
                                                                                                ;; def=FStar.LexicographicOrdering.fst(91,21-94,42); use=FStar.LexicographicOrdering.fst(91,21-94,42)
                                                                                                (forall
                                                                                                  ((@x31
                                                                                                    Term)
                                                                                                   (@x32
                                                                                                    Term))
                                                                                                 (! (implies
                                                                                                   (and
                                                                                                    (HasType
                                                                                                     @x31
                                                                                                     (Prims.dtuple2
                                                                                                      uu___2820
                                                                                                      uu___2819
                                                                                                      x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                                                      (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                                                       uu___2819
                                                                                                       uu___2820)))
                                                                                                    (HasType
                                                                                                     @x32
                                                                                                     (Prims.squash
                                                                                                      (ApplyTT
                                                                                                       (ApplyTT
                                                                                                        (ApplyTT
                                                                                                         (ApplyTT
                                                                                                          (ApplyTT
                                                                                                           (ApplyTT
                                                                                                            (FStar.LexicographicOrdering.lex_t@tok
                                                                                                             uu___2820
                                                                                                             uu___2819)
                                                                                                            x_57ab93d61de8f4a5efd37cb481ff6cfd_2)
                                                                                                           x_6577a5386f1b9e4dbb7283e29c112df7_3)
                                                                                                          x_fa6ada7c4454a5edb44c1fdb210326e0_4)
                                                                                                         x_9795dddf21cc661908841f704a21e326_5)
                                                                                                        @x31)
                                                                                                       (Prims.Mkdtuple2
                                                                                                        uu___2820
                                                                                                        uu___2819
                                                                                                        x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                                                        (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                                                         uu___2819
                                                                                                         uu___2820)
                                                                                                        x_b9372457e87d7a9ee5fcd30270687f72_6
                                                                                                        @x15)))))
                                                                                                   ;; def=FStar.LexicographicOrdering.fst(79,9-94,42); use=FStar.LexicographicOrdering.fst(91,21-94,42)
                                                                                                   (or
                                                                                                    label_20
                                                                                                    ;; def=FStar.LexicographicOrdering.fst(79,9-94,42); use=FStar.LexicographicOrdering.fst(91,21-94,42)
                                                                                                    (Valid
                                                                                                     ;; def=FStar.LexicographicOrdering.fst(79,9-94,42); use=FStar.LexicographicOrdering.fst(91,21-94,42)
                                                                                                     (Prims.precedes
                                                                                                      uu___2819
                                                                                                      uu___2819
                                                                                                      (FStar.WellFounded.acc
                                                                                                       uu___2819
                                                                                                       (ApplyTT
                                                                                                        x_6577a5386f1b9e4dbb7283e29c112df7_3
                                                                                                        x_b9372457e87d7a9ee5fcd30270687f72_6)
                                                                                                       (ApplyTT
                                                                                                        x_9795dddf21cc661908841f704a21e326_5
                                                                                                        x_b9372457e87d7a9ee5fcd30270687f72_6)
                                                                                                       @x15)
                                                                                                      (FStar.WellFounded.acc
                                                                                                       uu___2819
                                                                                                       (ApplyTT
                                                                                                        x_6577a5386f1b9e4dbb7283e29c112df7_3
                                                                                                        x_b9372457e87d7a9ee5fcd30270687f72_6)
                                                                                                       (ApplyTT
                                                                                                        x_9795dddf21cc661908841f704a21e326_5
                                                                                                        x_b9372457e87d7a9ee5fcd30270687f72_6)
                                                                                                       @x8)
                                                                                                      (let
                                                                                                        ((@lb33
                                                                                                          @x9))
                                                                                                       (ApplyTT
                                                                                                        (ApplyTT
                                                                                                         (FStar.WellFounded.AccIntro_@access_smaller
                                                                                                          @lb33)
                                                                                                         @x15)
                                                                                                        @x19))
                                                                                                      @x9))))
                                                                                                  :qid
                                                                                                   @query.61))
                                                                                                ;; def=Prims.fst(322,2-322,58); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                                (forall
                                                                                                  ((@x31
                                                                                                    Term))
                                                                                                 (! (implies
                                                                                                   (and
                                                                                                    (HasType
                                                                                                     @x31
                                                                                                     (Tm_arrow_8ff8d28bd59303e137e272133b549e24
                                                                                                      uu___2820
                                                                                                      uu___2819
                                                                                                      @x15))
                                                                                                    ;; def=Prims.fst(322,26-322,41); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                                    (=
                                                                                                     @x31
                                                                                                     (ApplyTT
                                                                                                      (ApplyTT
                                                                                                       @x12
                                                                                                       @x15)
                                                                                                      (let
                                                                                                        ((@lb32
                                                                                                          @x9))
                                                                                                       (ApplyTT
                                                                                                        (ApplyTT
                                                                                                         (FStar.WellFounded.AccIntro_@access_smaller
                                                                                                          @lb32)
                                                                                                         @x15)
                                                                                                        @x19))))
                                                                                                    ;; def=FStar.WellFounded.fst(38,15-38,29); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                                    (=
                                                                                                     (ApplyTT
                                                                                                      (ApplyTT
                                                                                                       @x12
                                                                                                       @x15)
                                                                                                      (let
                                                                                                        ((@lb32
                                                                                                          @x9))
                                                                                                       (ApplyTT
                                                                                                        (ApplyTT
                                                                                                         (FStar.WellFounded.AccIntro_@access_smaller
                                                                                                          @lb32)
                                                                                                         @x15)
                                                                                                        @x19)))
                                                                                                     @x31))
                                                                                                   ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                                   (forall
                                                                                                     ((@x32
                                                                                                       Term))
                                                                                                    (! (implies
                                                                                                      (and
                                                                                                       (HasType
                                                                                                        @x32
                                                                                                        (FStar.WellFounded.acc
                                                                                                         (U_max
                                                                                                          uu___2819
                                                                                                          uu___2820)
                                                                                                         (Prims.dtuple2
                                                                                                          uu___2820
                                                                                                          uu___2819
                                                                                                          x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                                                          (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                                                           uu___2819
                                                                                                           uu___2820))
                                                                                                         (FStar.LexicographicOrdering.lex_t
                                                                                                          uu___2820
                                                                                                          uu___2819
                                                                                                          x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                                                          x_6577a5386f1b9e4dbb7283e29c112df7_3
                                                                                                          x_fa6ada7c4454a5edb44c1fdb210326e0_4
                                                                                                          x_9795dddf21cc661908841f704a21e326_5)
                                                                                                         (Prims.Mkdtuple2
                                                                                                          uu___2820
                                                                                                          uu___2819
                                                                                                          x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                                                          (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                                                           uu___2819
                                                                                                           uu___2820)
                                                                                                          x_b9372457e87d7a9ee5fcd30270687f72_6
                                                                                                          @x15)))
                                                                                                       ;; def=FStar.LexicographicOrdering.fst(77,14-94,42); use=FStar.LexicographicOrdering.fst(79,9-94,42)
                                                                                                       (=
                                                                                                        (FStar.WellFounded.AccIntro
                                                                                                         (U_max
                                                                                                          uu___2819
                                                                                                          uu___2820)
                                                                                                         (Prims.dtuple2
                                                                                                          uu___2820
                                                                                                          uu___2819
                                                                                                          x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                                                          (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                                                           uu___2819
                                                                                                           uu___2820))
                                                                                                         (FStar.LexicographicOrdering.lex_t
                                                                                                          uu___2820
                                                                                                          uu___2819
                                                                                                          x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                                                          x_6577a5386f1b9e4dbb7283e29c112df7_3
                                                                                                          x_fa6ada7c4454a5edb44c1fdb210326e0_4
                                                                                                          x_9795dddf21cc661908841f704a21e326_5)
                                                                                                         (Prims.Mkdtuple2
                                                                                                          uu___2820
                                                                                                          uu___2819
                                                                                                          x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                                                          (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                                                           uu___2819
                                                                                                           uu___2820)
                                                                                                          x_b9372457e87d7a9ee5fcd30270687f72_6
                                                                                                          @x15)
                                                                                                         (ApplyTT
                                                                                                          (ApplyTT
                                                                                                           @x12
                                                                                                           @x15)
                                                                                                          (let
                                                                                                            ((@lb33
                                                                                                              @x9))
                                                                                                           (ApplyTT
                                                                                                            (ApplyTT
                                                                                                             (FStar.WellFounded.AccIntro_@access_smaller
                                                                                                              @lb33)
                                                                                                             @x15)
                                                                                                            @x19))))
                                                                                                        @x32))
                                                                                                      ;; def=FStar.LexicographicOrdering.fst(76,60-76,106); use=FStar.LexicographicOrdering.fst(91,12-94,42)
                                                                                                      (or
                                                                                                       label_21
                                                                                                       ;; def=FStar.LexicographicOrdering.fst(76,60-76,106); use=FStar.LexicographicOrdering.fst(91,12-94,42)
                                                                                                       (=
                                                                                                        (Prims.Mkdtuple2
                                                                                                         uu___2820
                                                                                                         uu___2819
                                                                                                         x_57ab93d61de8f4a5efd37cb481ff6cfd_2
                                                                                                         (Tm_abs_9f9bc23f34cd027198c0bcbafa9ae9f3
                                                                                                          uu___2819
                                                                                                          uu___2820)
                                                                                                         x_b9372457e87d7a9ee5fcd30270687f72_6
                                                                                                         @x15)
                                                                                                        @x10)))
                                                                                                     :qid
                                                                                                      @query.63)))
                                                                                                  :qid
                                                                                                   @query.62))))
                                                                                              :qid
                                                                                               @query.60)))
                                                                                           :qid
                                                                                            @query.59)))
                                                                                        :qid
                                                                                         @query.58)))
                                                                                     :qid @query.57))))
                                                                                 :qid @query.56)))
                                                                              :qid @query.55))))
                                                                          :qid @query.54))))
                                                                      :qid @query.53)))
                                                                   :qid @query.52))))
                                                               :qid @query.51)))
                                                            :qid @query.50)))
                                                         :qid @query.49))))
                                                     :qid @query.48)))))
                                                :qid @query.30)))
                                             :qid @query.29)))
                                          :qid @query.28)))
                                       :qid @query.27)))
                                    :qid @query.26)))
                                 :qid @query.25)))
                              :qid @query.24))))
                          :qid @query.23))))
                      :qid @query.22)))))
                 :qid @query.4)))
              :qid @query.3)))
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
(echo "label_21")
(echo "label_20")
(echo "label_19")
(echo "label_18")
(echo "label_17")
(echo "label_16")
(echo "label_15")
(echo "label_14")
(echo "label_13")
(echo "label_12")
(echo "label_11")
(echo "label_10")
(echo "label_9")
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

; QUERY ID: (FStar.LexicographicOrdering.lex_t_wf_aux, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
; universe local constant
(declare-fun b () Universe)
(declare-fun label_1 () Bool)


; x: _ -> well_founded (_ x)
(declare-fun Tm_arrow_5dbc3dfa5b57e1572d5d420104425158 (Term Universe Term Term Universe) Term)
; kinding_Tm_arrow_5dbc3dfa5b57e1572d5d420104425158
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(99,13-99,15); use=FStar.LexicographicOrdering.fst(99,4-99,15)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (HasType
     (Tm_arrow_5dbc3dfa5b57e1572d5d420104425158 @x0 @u1 @x2 @x3 @u4)
     (Tm_type (U_max @u4 @u1)))
    :pattern
     ((HasType
       (Tm_arrow_5dbc3dfa5b57e1572d5d420104425158 @x0 @u1 @x2 @x3 @u4)
       (Tm_type (U_max @u4 @u1))))
    :qid kinding_Tm_arrow_5dbc3dfa5b57e1572d5d420104425158))
  :named kinding_Tm_arrow_5dbc3dfa5b57e1572d5d420104425158))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(99,13-99,15); use=FStar.LexicographicOrdering.fst(99,4-99,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@u6 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_5dbc3dfa5b57e1572d5d420104425158 @x2 @u3 @x4 @x5 @u6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_5dbc3dfa5b57e1572d5d420104425158 @x2 @u3 @x4 @x5 @u6)))
    :qid FStar.LexicographicOrdering_pre_typing_Tm_arrow_5dbc3dfa5b57e1572d5d420104425158))
  :named FStar.LexicographicOrdering_pre_typing_Tm_arrow_5dbc3dfa5b57e1572d5d420104425158))
; interpretation_Tm_arrow_5dbc3dfa5b57e1572d5d420104425158
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(99,13-99,15); use=FStar.LexicographicOrdering.fst(99,4-99,15)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5dbc3dfa5b57e1572d5d420104425158 @x1 @u2 @x3 @x4 @u5))
     (and
      ;; def=FStar.LexicographicOrdering.fst(99,13-99,15); use=FStar.LexicographicOrdering.fst(99,4-99,15)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         (HasType
          (ApplyTT @x0 @x6)
          (FStar.WellFounded.well_founded @u2 (ApplyTT @x3 @x6) (ApplyTT @x4 @x6))))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_5dbc3dfa5b57e1572d5d420104425158.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5dbc3dfa5b57e1572d5d420104425158 @x1 @u2 @x3 @x4 @u5)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_5dbc3dfa5b57e1572d5d420104425158))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_5dbc3dfa5b57e1572d5d420104425158))






; Encoding query formula : forall (_: Type)
;   (_: (_: _ -> Type))
;   (_: FStar.WellFounded.binrel _)
;   (_: (x: _ -> FStar.WellFounded.binrel (_ x)))
;   (wf_a: FStar.WellFounded.well_founded _)
;   (wf_b: (x: _ -> FStar.WellFounded.well_founded (_ x)))
;   (_: x: _ & _ x).
;   (* - Could not prove post-condition *) forall (b: _) (b: _ b). _ == (| b, b |) ==> (| b, b |) == _
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lex_t_wf’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 b a))
       (HasType @x2 (FStar.WellFounded.binrel a @x0))
       (HasType @x3 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x0 b @x1 a))
       (HasType @x4 (FStar.WellFounded.well_founded a @x0 @x2))
       (HasType @x5 (Tm_arrow_5dbc3dfa5b57e1572d5d420104425158 @x0 b @x1 @x3 a))
       (HasType @x6 (Prims.dtuple2 a b @x0 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x0 b a @x1))))
      ;; def=Prims.fst(381,28-381,49); use=FStar.LexicographicOrdering.fst(100,20-100,72)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 @x0)
         ;; def=Prims.fst(381,28-381,49); use=FStar.LexicographicOrdering.fst(100,20-100,72)
         (forall ((@x8 Term))
          (! (implies
            (and
             (HasType @x8 (ApplyTT @x1 @x7))
             ;; def=FStar.LexicographicOrdering.fst(100,6-100,16); use=FStar.LexicographicOrdering.fst(100,20-100,72)
             (=
              @x6
              (Prims.Mkdtuple2 a b @x0 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x0 b a @x1) @x7 @x8)))
            ;; def=FStar.LexicographicOrdering.fst(61,42-100,16); use=FStar.LexicographicOrdering.fst(100,20-100,72)
            (or
             label_1
             ;; def=FStar.LexicographicOrdering.fst(61,42-100,16); use=FStar.LexicographicOrdering.fst(100,20-100,72)
             (=
              (Prims.Mkdtuple2 a b @x0 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x0 b a @x1) @x7 @x8)
              @x6)))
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

; QUERY ID: (FStar.LexicographicOrdering.lex_t_wf, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun
 FStar.LexicographicOrdering.lex_t_wf
 (Universe Universe Term Term Term Term Term Term)
 Term)
(declare-fun
 FStar.LexicographicOrdering.lex_t_wf_aux
 (Universe Universe Term Term Term Term Term Term Term Term Term Term Term)
 Term)
; Fuel-instrumented function name
(declare-fun
 FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented
 (Fuel Universe Universe Term Term Term Term Term Term Term Term Term Term Term)
 Term)
; Token for fuel-instrumented partial applications
(declare-fun
 FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token
 (Universe Universe)
 Term)
(declare-fun FStar.LexicographicOrdering.lex_t_wf_aux@tok (Universe Universe) Term)
(declare-fun FStar.Nonempty.nonempty (Universe Term) Term)
(declare-fun FStar.WellFounded.is_well_founded (Universe Term Term) Term)
(declare-fun Prims.t2b (Term) Term)
(declare-fun Tm_abs_28037b762c4d6ee826b59de65aa44d47 (Term Universe Term) Term)
(declare-fun
 Tm_abs_8fac268fb13499c598880030ae85feef
 (Universe Universe Term Term Term Term Term Term)
 Term)
; x: a -> well_founded (r_b x)
(declare-fun Tm_arrow_5dbc3dfa5b57e1572d5d420104425158 (Term Universe Term Term Universe) Term)
; x: a ->     acc_x: acc r_a x ->     wf_b: (x0: a{closure r_a x0 x} -> well_founded (r_b x0)) ->     y: b x ->     acc_y: acc (r_b x) y ->     t: x: a & b x ->     p_t: squash (lex_t r_a r_b t (| x, y |))   -> Tot (acc (lex_t r_a r_b) t)
(declare-fun Tm_arrow_7b1456e014955d12f034a14be62dfd8a (Universe Universe) Term)
; x0: a{closure r_a x0 x} -> well_founded (r_b x0)
(declare-fun
 Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7
 (Universe Term Term Term Universe Term Term)
 Term)
; _: x: _ & _ x -> acc (lex_t _ _) _
(declare-fun Tm_arrow_b6dcfbd9caae790709bd045ea1abc388 (Universe Universe Term Term Term Term) Term)
(declare-fun Tm_refine_0a072959e7be7be61159772bf968ea07 (Term) Term)
(declare-fun Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3 (Universe Term Term Term) Term)
; Inner let rec
(declare-fun inner_let_rec_FStar.LexicographicOrdering_389 () Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf_aux; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
  (forall
    ((@u0 Universe)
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
     (@x11 Term)
     (@x12 Term))
   (! (=
     (FStar.LexicographicOrdering.lex_t_wf_aux
      @u0
      @u1
      @x2
      @x3
      @x4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12)
     (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented
      MaxFuel
      @u0
      @u1
      @x2
      @x3
      @x4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12))
    :pattern
     ((FStar.LexicographicOrdering.lex_t_wf_aux
       @u0
       @u1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid @fuel_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented))
  :named @fuel_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf_aux; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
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
     (@x13 Term))
   (! (=
     (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented
      (SFuel @u0)
      @u1
      @u2
      @x3
      @x4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12
      @x13)
     (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented
      ZFuel
      @u1
      @u2
      @x3
      @x4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12
      @x13))
    :pattern
     ((FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented
       (SFuel @u0)
       @u1
       @u2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13))
    :qid @fuel_irrelevance_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented))
  :named @fuel_irrelevance_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf_aux; Namespace FStar.LexicographicOrdering
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.LexicographicOrdering.lex_t @u0 @u1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t@tok @u0 @u1) @x2) @x3) @x4)
      @x5))
    :pattern ((FStar.LexicographicOrdering.lex_t @u0 @u1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_0569a456043c1dedd099df2e9c25b85e))
  :named @kick_partial_app_0569a456043c1dedd099df2e9c25b85e))
; kick_partial_app
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf_aux; Namespace FStar.LexicographicOrdering
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u0) @x1) @x2))
    :pattern ((FStar.ReflexiveTransitiveClosure.closure @u0 @x1 @x2))
    :qid @kick_partial_app_96afeb94b28a505b5d51d14d0feb16fd))
  :named @kick_partial_app_96afeb94b28a505b5d51d14d0feb16fd))
; kick_partial_app
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf; Namespace FStar.LexicographicOrdering
(assert
 (! (forall
    ((@u0 Universe)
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
     (@x11 Term)
     (@x12 Term))
   (! (=
     (FStar.LexicographicOrdering.lex_t_wf_aux
      @u0
      @u1
      @x2
      @x3
      @x4
      @x5
      @x6
      @x7
      @x8
      @x9
      @x10
      @x11
      @x12)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t_wf_aux@tok @u0 @u1) @x2) @x3)
              @x4)
             @x5)
            @x6)
           @x7)
          @x8)
         @x9)
        @x10)
       @x11)
      @x12))
    :pattern
     ((FStar.LexicographicOrdering.lex_t_wf_aux
       @u0
       @u1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid @kick_partial_app_a5de56fe41ef53d91121934cf7d1bcc4))
  :named @kick_partial_app_a5de56fe41ef53d91121934cf7d1bcc4))
; interpretation_Tm_arrow_5dbc3dfa5b57e1572d5d420104425158
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(61,15-65,36); use=FStar.LexicographicOrdering.fsti(65,11-65,12)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5dbc3dfa5b57e1572d5d420104425158 @x1 @u2 @x3 @x4 @u5))
     (and
      ;; def=FStar.LexicographicOrdering.fsti(61,15-65,36); use=FStar.LexicographicOrdering.fsti(65,11-65,12)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         (HasType
          (ApplyTT @x0 @x6)
          (FStar.WellFounded.well_founded @u2 (ApplyTT @x3 @x6) (ApplyTT @x4 @x6))))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_5dbc3dfa5b57e1572d5d420104425158.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5dbc3dfa5b57e1572d5d420104425158 @x1 @u2 @x3 @x4 @u5)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_5dbc3dfa5b57e1572d5d420104425158))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_5dbc3dfa5b57e1572d5d420104425158))
; interpretation_Tm_arrow_7b1456e014955d12f034a14be62dfd8a
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf_aux; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(51,23-62,31); use=FStar.LexicographicOrdering.fst(51,25-62,31)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7b1456e014955d12f034a14be62dfd8a @u1 @u2))
     (and
      ;; def=FStar.LexicographicOrdering.fst(51,23-62,31); use=FStar.LexicographicOrdering.fst(51,25-62,31)
      (forall
        ((@x3 Term)
         (@x4 Term)
         (@x5 Term)
         (@x6 Term)
         (@x7 Term)
         (@x8 Term)
         (@x9 Term)
         (@x10 Term)
         (@x11 Term)
         (@x12 Term)
         (@x13 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x6 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x3 @u2 @x4 @u1))
          (HasType @x7 @x3)
          (HasType @x8 (FStar.WellFounded.acc @u1 @x3 @x5 @x7))
          (HasType @x9 (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u1 @x3 @x5 @x7 @u2 @x4 @x6))
          (HasType @x10 (ApplyTT @x4 @x7))
          (HasType @x11 (FStar.WellFounded.acc @u2 (ApplyTT @x4 @x7) (ApplyTT @x6 @x7) @x10))
          (HasType
           @x12
           (Prims.dtuple2 @u1 @u2 @x3 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4)))
          (HasType
           @x13
           (Prims.squash
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t@tok @u1 @u2) @x3) @x4)
                @x5)
               @x6)
              @x12)
             (Prims.Mkdtuple2
              @u1
              @u2
              @x3
              (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4)
              @x7
              @x10)))))
         (HasType
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7)
                @x8)
               @x9)
              @x10)
             @x11)
            @x12)
           @x13)
          (FStar.WellFounded.acc
           (U_max @u2 @u1)
           (Prims.dtuple2 @u1 @u2 @x3 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4))
           (FStar.LexicographicOrdering.lex_t @u1 @u2 @x3 @x4 @x5 @x6)
           @x12)))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7)
                @x8)
               @x9)
              @x10)
             @x11)
            @x12)
           @x13))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_7b1456e014955d12f034a14be62dfd8a.1))
      (IsTotFun @x0)
      ;; def=FStar.LexicographicOrdering.fst(51,23-62,31); use=FStar.LexicographicOrdering.fst(51,25-62,31)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_7b1456e014955d12f034a14be62dfd8a.2))
      ;; def=FStar.LexicographicOrdering.fst(51,23-62,31); use=FStar.LexicographicOrdering.fst(51,25-62,31)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_7b1456e014955d12f034a14be62dfd8a.3))
      ;; def=FStar.LexicographicOrdering.fst(51,23-62,31); use=FStar.LexicographicOrdering.fst(51,25-62,31)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_7b1456e014955d12f034a14be62dfd8a.4))
      ;; def=FStar.LexicographicOrdering.fst(51,23-62,31); use=FStar.LexicographicOrdering.fst(51,25-62,31)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x6 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x3 @u2 @x4 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_7b1456e014955d12f034a14be62dfd8a.5))
      ;; def=FStar.LexicographicOrdering.fst(51,23-62,31); use=FStar.LexicographicOrdering.fst(51,25-62,31)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x6 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x3 @u2 @x4 @u1))
          (HasType @x7 @x3))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_7b1456e014955d12f034a14be62dfd8a.6))
      ;; def=FStar.LexicographicOrdering.fst(51,23-62,31); use=FStar.LexicographicOrdering.fst(51,25-62,31)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x6 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x3 @u2 @x4 @u1))
          (HasType @x7 @x3)
          (HasType @x8 (FStar.WellFounded.acc @u1 @x3 @x5 @x7)))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_7b1456e014955d12f034a14be62dfd8a.7))
      ;; def=FStar.LexicographicOrdering.fst(51,23-62,31); use=FStar.LexicographicOrdering.fst(51,25-62,31)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x6 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x3 @u2 @x4 @u1))
          (HasType @x7 @x3)
          (HasType @x8 (FStar.WellFounded.acc @u1 @x3 @x5 @x7))
          (HasType @x9 (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u1 @x3 @x5 @x7 @u2 @x4 @x6)))
         (IsTotFun
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)
           @x9)))
        :pattern
         ((ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)
           @x9))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_7b1456e014955d12f034a14be62dfd8a.8))
      ;; def=FStar.LexicographicOrdering.fst(51,23-62,31); use=FStar.LexicographicOrdering.fst(51,25-62,31)
      (forall
        ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x6 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x3 @u2 @x4 @u1))
          (HasType @x7 @x3)
          (HasType @x8 (FStar.WellFounded.acc @u1 @x3 @x5 @x7))
          (HasType @x9 (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u1 @x3 @x5 @x7 @u2 @x4 @x6))
          (HasType @x10 (ApplyTT @x4 @x7)))
         (IsTotFun
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)
            @x9)
           @x10)))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)
            @x9)
           @x10))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_7b1456e014955d12f034a14be62dfd8a.9))
      ;; def=FStar.LexicographicOrdering.fst(51,23-62,31); use=FStar.LexicographicOrdering.fst(51,25-62,31)
      (forall
        ((@x3 Term)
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
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x6 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x3 @u2 @x4 @u1))
          (HasType @x7 @x3)
          (HasType @x8 (FStar.WellFounded.acc @u1 @x3 @x5 @x7))
          (HasType @x9 (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u1 @x3 @x5 @x7 @u2 @x4 @x6))
          (HasType @x10 (ApplyTT @x4 @x7))
          (HasType @x11 (FStar.WellFounded.acc @u2 (ApplyTT @x4 @x7) (ApplyTT @x6 @x7) @x10)))
         (IsTotFun
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)
             @x9)
            @x10)
           @x11)))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)
             @x9)
            @x10)
           @x11))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_7b1456e014955d12f034a14be62dfd8a.10))
      ;; def=FStar.LexicographicOrdering.fst(51,23-62,31); use=FStar.LexicographicOrdering.fst(51,25-62,31)
      (forall
        ((@x3 Term)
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
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x6 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x3 @u2 @x4 @u1))
          (HasType @x7 @x3)
          (HasType @x8 (FStar.WellFounded.acc @u1 @x3 @x5 @x7))
          (HasType @x9 (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u1 @x3 @x5 @x7 @u2 @x4 @x6))
          (HasType @x10 (ApplyTT @x4 @x7))
          (HasType @x11 (FStar.WellFounded.acc @u2 (ApplyTT @x4 @x7) (ApplyTT @x6 @x7) @x10))
          (HasType
           @x12
           (Prims.dtuple2 @u1 @u2 @x3 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4))))
         (IsTotFun
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)
              @x9)
             @x10)
            @x11)
           @x12)))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)
              @x9)
             @x10)
            @x11)
           @x12))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_7b1456e014955d12f034a14be62dfd8a.11))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7b1456e014955d12f034a14be62dfd8a @u1 @u2)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_7b1456e014955d12f034a14be62dfd8a))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_7b1456e014955d12f034a14be62dfd8a))
; interpretation_Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf_aux; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(57,28-57,75); use=FStar.LexicographicOrdering.fst(57,28-57,75)
  (forall
    ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u1 @x2 @x3 @x4 @u5 @x6 @x7))
     (and
      ;; def=FStar.LexicographicOrdering.fst(57,28-57,75); use=FStar.LexicographicOrdering.fst(57,28-57,75)
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 (Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3 @u1 @x2 @x3 @x4))
         (HasType
          (ApplyTT @x0 @x8)
          (FStar.WellFounded.well_founded @u5 (ApplyTT @x6 @x8) (ApplyTT @x7 @x8))))
        :pattern ((ApplyTT @x0 @x8))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u1 @x2 @x3 @x4 @u5 @x6 @x7)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7))
; interpretation_Tm_arrow_b6dcfbd9caae790709bd045ea1abc388
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(53,23-53,34); use=FStar.LexicographicOrdering.fst(99,4-99,12)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b6dcfbd9caae790709bd045ea1abc388 @u1 @u2 @x3 @x4 @x5 @x6))
     (and
      ;; def=FStar.LexicographicOrdering.fsti(53,23-53,34); use=FStar.LexicographicOrdering.fst(99,4-99,12)
      (forall ((@x7 Term))
       (! (implies
         (HasType
          @x7
          (Prims.dtuple2 @u1 @u2 @x3 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4)))
         (HasType
          (ApplyTT @x0 @x7)
          (FStar.WellFounded.acc
           (U_max @u1 @u2)
           (Prims.dtuple2 @u1 @u2 @x3 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4))
           (FStar.LexicographicOrdering.lex_t @u1 @u2 @x3 @x4 @x5 @x6)
           @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_b6dcfbd9caae790709bd045ea1abc388.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b6dcfbd9caae790709bd045ea1abc388 @u1 @u2 @x3 @x4 @x5 @x6)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_b6dcfbd9caae790709bd045ea1abc388))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_b6dcfbd9caae790709bd045ea1abc388))
; Equation for FStar.WellFounded.is_well_founded
;;; Fact-ids: Name FStar.WellFounded.is_well_founded; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(64,4-64,19); use=FStar.WellFounded.fst(64,4-64,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.WellFounded.is_well_founded @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_28037b762c4d6ee826b59de65aa44d47 @x1 @u0 @x2)))
    :pattern ((FStar.WellFounded.is_well_founded @u0 @x1 @x2))
    :qid defn_equation_FStar.WellFounded.is_well_founded))
  :named defn_equation_FStar.WellFounded.is_well_founded))
; Equation for FStar.LexicographicOrdering.lex_t_wf
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(99,4-99,12); use=FStar.LexicographicOrdering.fst(99,4-99,12)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.LexicographicOrdering.lex_t_wf @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_abs_8fac268fb13499c598880030ae85feef @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :pattern ((FStar.LexicographicOrdering.lex_t_wf @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_FStar.LexicographicOrdering.lex_t_wf))
  :named equation_FStar.LexicographicOrdering.lex_t_wf))
; Equation for FStar.WellFounded.is_well_founded
;;; Fact-ids: Name FStar.WellFounded.is_well_founded; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(64,4-64,19); use=FStar.WellFounded.fst(64,4-64,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.WellFounded.is_well_founded @u0 @x1 @x2))
     ;; def=FStar.WellFounded.fst(65,2-65,36); use=FStar.WellFounded.fst(65,2-65,36)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.WellFounded.fst(65,16-65,36); use=FStar.WellFounded.fst(65,16-65,36)
        (Valid
         ;; def=FStar.WellFounded.fst(65,16-65,36); use=FStar.WellFounded.fst(65,16-65,36)
         (FStar.Nonempty.nonempty @u0 (FStar.WellFounded.acc @u0 @x1 @x2 @x3))))
       :qid equation_FStar.WellFounded.is_well_founded.1)))
    :pattern ((FStar.WellFounded.is_well_founded @u0 @x1 @x2))
    :qid equation_FStar.WellFounded.is_well_founded))
  :named equation_FStar.WellFounded.is_well_founded))
; Equation for fuel-instrumented recursive function: FStar.LexicographicOrdering.lex_t_wf_aux
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf_aux; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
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
     (@x13 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
      (HasType @x5 (FStar.WellFounded.binrel @u1 @x3))
      (HasType @x6 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x3 @u2 @x4 @u1))
      (HasType @x7 @x3)
      (HasType @x8 (FStar.WellFounded.acc @u1 @x3 @x5 @x7))
      (HasType @x9 (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u1 @x3 @x5 @x7 @u2 @x4 @x6))
      (HasType @x10 (ApplyTT @x4 @x7))
      (HasType @x11 (FStar.WellFounded.acc @u2 (ApplyTT @x4 @x7) (ApplyTT @x6 @x7) @x10))
      (HasType
       @x12
       (Prims.dtuple2 @u1 @u2 @x3 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4)))
      (HasType
       @x13
       (Prims.squash
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t@tok @u1 @u2) @x3) @x4) @x5)
           @x6)
          @x12)
         (Prims.Mkdtuple2
          @u1
          @u2
          @x3
          (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4)
          @x7
          @x10)))))
     (=
      (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented
       (SFuel @u0)
       @u1
       @u2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13)
      (let ((@lb14 @x12))
       (let ((@lb15 (Prims.t2b (ApplyTT (ApplyTT @x5 (Prims.Mkdtuple2_@_1 @lb14)) @x7))))
        (ite
         (= @lb15 (BoxBool true))
         (FStar.WellFounded.AccIntro
          (U_max @u2 @u1)
          (Prims.dtuple2 @u1 @u2 @x3 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4))
          (FStar.LexicographicOrdering.lex_t @u1 @u2 @x3 @x4 @x5 @x6)
          (Prims.Mkdtuple2
           @u1
           @u2
           @x3
           (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4)
           (Prims.Mkdtuple2_@_1 @lb14)
           (Prims.Mkdtuple2_@_2 @lb14))
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTF
                    (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u1 @u2)
                    @u0)
                   @x3)
                  @x4)
                 @x5)
                @x6)
               (Prims.Mkdtuple2_@_1 @lb14))
              (let ((@lb16 @x8))
               (ApplyTT
                (ApplyTT
                 (FStar.WellFounded.AccIntro_@access_smaller @lb16)
                 (Prims.Mkdtuple2_@_1 @lb14))
                Tm_unit)))
             @x9)
            (Prims.Mkdtuple2_@_2 @lb14))
           (ApplyTT (ApplyTT @x9 (Prims.Mkdtuple2_@_1 @lb14)) (Prims.Mkdtuple2_@_2 @lb14))))
         inner_let_rec_FStar.LexicographicOrdering_389)))))
    :weight 0
    :pattern
     ((FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented
       (SFuel @u0)
       @u1
       @u2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13))
    :qid equation_with_fuel_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented))
  :named equation_with_fuel_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented))
; Fuel token correspondence
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf_aux; Namespace FStar.LexicographicOrdering
(assert
 (! (and
   ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
   (forall
     ((@u0 Fuel)
      (@u1 Universe)
      (@u2 Universe)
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
      (@x13 Term))
    (! (=
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTF
                  (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u1 @u2)
                  @u0)
                 @x3)
                @x4)
               @x5)
              @x6)
             @x7)
            @x8)
           @x9)
          @x10)
         @x11)
        @x12)
       @x13)
      (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented
       @u0
       @u1
       @u2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13))
     :pattern
      ((ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTF
                   (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u1 @u2)
                   @u0)
                  @x3)
                 @x4)
                @x5)
               @x6)
              @x7)
             @x8)
            @x9)
           @x10)
          @x11)
         @x12)
        @x13))
     :qid fuel_token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token))
   ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (and
      (IsTotFun (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1))
      ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
      (forall ((@u2 Fuel))
       (! (IsTotFun
         (ApplyTF (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1) @u2))
        :pattern
         ((ApplyTF (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1) @u2))
        :qid
         fuel_token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token.2))
      ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
      (forall ((@u2 Fuel) (@x3 Term))
       (! (IsTotFun
         (ApplyTT
          (ApplyTF (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1) @u2)
          @x3))
        :pattern
         ((ApplyTT
           (ApplyTF (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1) @u2)
           @x3))
        :qid
         fuel_token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token.3))
      ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
      (forall ((@u2 Fuel) (@x3 Term) (@x4 Term))
       (! (IsTotFun
         (ApplyTT
          (ApplyTT
           (ApplyTF (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1) @u2)
           @x3)
          @x4))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTF (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1) @u2)
            @x3)
           @x4))
        :qid
         fuel_token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token.4))
      ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
      (forall ((@u2 Fuel) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (IsTotFun
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTF (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1) @u2)
            @x3)
           @x4)
          @x5))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTF (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1) @u2)
             @x3)
            @x4)
           @x5))
        :qid
         fuel_token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token.5))
      ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
      (forall ((@u2 Fuel) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (IsTotFun
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTF (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1) @u2)
             @x3)
            @x4)
           @x5)
          @x6))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTF
               (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1)
               @u2)
              @x3)
             @x4)
            @x5)
           @x6))
        :qid
         fuel_token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token.6))
      ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
      (forall ((@u2 Fuel) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (IsTotFun
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTF
               (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1)
               @u2)
              @x3)
             @x4)
            @x5)
           @x6)
          @x7))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTF
                (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1)
                @u2)
               @x3)
              @x4)
             @x5)
            @x6)
           @x7))
        :qid
         fuel_token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token.7))
      ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
      (forall ((@u2 Fuel) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (IsTotFun
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTF
                (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1)
                @u2)
               @x3)
              @x4)
             @x5)
            @x6)
           @x7)
          @x8))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTF
                 (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1)
                 @u2)
                @x3)
               @x4)
              @x5)
             @x6)
            @x7)
           @x8))
        :qid
         fuel_token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token.8))
      ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
      (forall
        ((@u2 Fuel) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
       (! (IsTotFun
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTF
                 (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1)
                 @u2)
                @x3)
               @x4)
              @x5)
             @x6)
            @x7)
           @x8)
          @x9))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTF
                  (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1)
                  @u2)
                 @x3)
                @x4)
               @x5)
              @x6)
             @x7)
            @x8)
           @x9))
        :qid
         fuel_token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token.9))
      ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
      (forall
        ((@u2 Fuel)
         (@x3 Term)
         (@x4 Term)
         (@x5 Term)
         (@x6 Term)
         (@x7 Term)
         (@x8 Term)
         (@x9 Term)
         (@x10 Term))
       (! (IsTotFun
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTF
                  (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1)
                  @u2)
                 @x3)
                @x4)
               @x5)
              @x6)
             @x7)
            @x8)
           @x9)
          @x10))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTF
                   (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1)
                   @u2)
                  @x3)
                 @x4)
                @x5)
               @x6)
              @x7)
             @x8)
            @x9)
           @x10))
        :qid
         fuel_token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token.10))
      ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
      (forall
        ((@u2 Fuel)
         (@x3 Term)
         (@x4 Term)
         (@x5 Term)
         (@x6 Term)
         (@x7 Term)
         (@x8 Term)
         (@x9 Term)
         (@x10 Term)
         (@x11 Term))
       (! (IsTotFun
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTF
                   (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1)
                   @u2)
                  @x3)
                 @x4)
                @x5)
               @x6)
              @x7)
             @x8)
            @x9)
           @x10)
          @x11))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTF
                    (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1)
                    @u2)
                   @x3)
                  @x4)
                 @x5)
                @x6)
               @x7)
              @x8)
             @x9)
            @x10)
           @x11))
        :qid
         fuel_token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token.11))
      ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
      (forall
        ((@u2 Fuel)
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
       (! (IsTotFun
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTF
                    (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1)
                    @u2)
                   @x3)
                  @x4)
                 @x5)
                @x6)
               @x7)
              @x8)
             @x9)
            @x10)
           @x11)
          @x12))
        :pattern
         ((ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTF
                     (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token @u0 @u1)
                     @u2)
                    @x3)
                   @x4)
                  @x5)
                 @x6)
                @x7)
               @x8)
              @x9)
             @x10)
            @x11)
           @x12))
        :qid
         fuel_token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token.12)))
     :qid
      fuel_token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token.1)))
  :named fuel_token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented_token))
; function token typing
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf_aux; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.LexicographicOrdering.lex_t_wf_aux@tok @u0 @u1)
     (Tm_arrow_7b1456e014955d12f034a14be62dfd8a @u0 @u1))
    :pattern ((FStar.LexicographicOrdering.lex_t_wf_aux@tok @u0 @u1))
    :qid function_token_typing_FStar.LexicographicOrdering.lex_t_wf_aux))
  :named function_token_typing_FStar.LexicographicOrdering.lex_t_wf_aux))
; haseq for Tm_refine_0a072959e7be7be61159772bf968ea07
;;; Fact-ids: Name Prims.t2b; Namespace Prims
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Prims.fst(636,37-636,58)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0))))
    :qid haseqTm_refine_0a072959e7be7be61159772bf968ea07))
  :named haseqTm_refine_0a072959e7be7be61159772bf968ea07))
; haseq for Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf_aux; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(57,28-57,50); use=FStar.LexicographicOrdering.fst(57,28-57,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b344e635972df45b5f6dcb6ee7f62ab3))
  :named haseqTm_refine_b344e635972df45b5f6dcb6ee7f62ab3))
; interpretation_Tm_abs_28037b762c4d6ee826b59de65aa44d47
;;; Fact-ids: Name FStar.WellFounded.is_well_founded; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(65,2-65,36); use=FStar.WellFounded.fst(65,2-65,36)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_28037b762c4d6ee826b59de65aa44d47 @x1 @u2 @x3) @x0)
     (FStar.Nonempty.nonempty @u2 (FStar.WellFounded.acc @u2 @x1 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_28037b762c4d6ee826b59de65aa44d47 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_28037b762c4d6ee826b59de65aa44d47))
  :named interpretation_Tm_abs_28037b762c4d6ee826b59de65aa44d47))
; interpretation_Tm_abs_8fac268fb13499c598880030ae85feef
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(100,20-100,72); use=FStar.LexicographicOrdering.fst(100,20-100,72)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (ApplyTT (Tm_abs_8fac268fb13499c598880030ae85feef @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8) @x0)
     (let ((@lb9 @x0))
      (FStar.WellFounded.AccIntro
       (U_max @u2 @u1)
       (Prims.dtuple2 @u1 @u2 @x3 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4))
       (FStar.LexicographicOrdering.lex_t @u1 @u2 @x3 @x4 @x5 @x6)
       (Prims.Mkdtuple2
        @u1
        @u2
        @x3
        (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4)
        (Prims.Mkdtuple2_@_1 @lb9)
        (Prims.Mkdtuple2_@_2 @lb9))
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t_wf_aux@tok @u1 @u2) @x3) @x4)
              @x5)
             @x6)
            (Prims.Mkdtuple2_@_1 @lb9))
           (ApplyTT @x7 (Prims.Mkdtuple2_@_1 @lb9)))
          @x8)
         (Prims.Mkdtuple2_@_2 @lb9))
        (ApplyTT (ApplyTT @x8 (Prims.Mkdtuple2_@_1 @lb9)) (Prims.Mkdtuple2_@_2 @lb9))))))
    :pattern
     ((ApplyTT (Tm_abs_8fac268fb13499c598880030ae85feef @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8) @x0))
    :qid interpretation_Tm_abs_8fac268fb13499c598880030ae85feef))
  :named interpretation_Tm_abs_8fac268fb13499c598880030ae85feef))
; kinding_Tm_arrow_5dbc3dfa5b57e1572d5d420104425158
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(61,15-65,36); use=FStar.LexicographicOrdering.fsti(65,11-65,12)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (HasType
     (Tm_arrow_5dbc3dfa5b57e1572d5d420104425158 @x0 @u1 @x2 @x3 @u4)
     (Tm_type (U_max @u1 @u4)))
    :pattern
     ((HasType
       (Tm_arrow_5dbc3dfa5b57e1572d5d420104425158 @x0 @u1 @x2 @x3 @u4)
       (Tm_type (U_max @u1 @u4))))
    :qid kinding_Tm_arrow_5dbc3dfa5b57e1572d5d420104425158))
  :named kinding_Tm_arrow_5dbc3dfa5b57e1572d5d420104425158))
; kinding_Tm_arrow_7b1456e014955d12f034a14be62dfd8a
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf_aux; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(51,23-62,31); use=FStar.LexicographicOrdering.fst(51,25-62,31)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_7b1456e014955d12f034a14be62dfd8a @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_7b1456e014955d12f034a14be62dfd8a @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_7b1456e014955d12f034a14be62dfd8a))
  :named kinding_Tm_arrow_7b1456e014955d12f034a14be62dfd8a))
; kinding_Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf_aux; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(57,28-57,75); use=FStar.LexicographicOrdering.fst(57,28-57,75)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u0 @x1 @x2 @x3 @u4 @x5 @x6)
     (Tm_type (U_max @u4 @u0)))
    :pattern
     ((HasType
       (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u0 @x1 @x2 @x3 @u4 @x5 @x6)
       (Tm_type (U_max @u4 @u0))))
    :qid kinding_Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7))
  :named kinding_Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7))
; kinding_Tm_arrow_b6dcfbd9caae790709bd045ea1abc388
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(53,23-53,34); use=FStar.LexicographicOrdering.fst(99,4-99,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_b6dcfbd9caae790709bd045ea1abc388 @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType
       (Tm_arrow_b6dcfbd9caae790709bd045ea1abc388 @u0 @u1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_b6dcfbd9caae790709bd045ea1abc388))
  :named kinding_Tm_arrow_b6dcfbd9caae790709bd045ea1abc388))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.WellFounded.is_well_founded; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(65,2-65,36); use=FStar.WellFounded.fst(65,2-65,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_28037b762c4d6ee826b59de65aa44d47 @x1 @u0 @x2)))
     ;; def=FStar.WellFounded.fst(65,2-65,36); use=FStar.WellFounded.fst(65,2-65,36)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.WellFounded.fst(65,16-65,36); use=FStar.WellFounded.fst(65,16-65,36)
        (Valid
         ;; def=FStar.WellFounded.fst(65,16-65,36); use=FStar.WellFounded.fst(65,16-65,36)
         (FStar.Nonempty.nonempty @u0 (FStar.WellFounded.acc @u0 @x1 @x2 @x3))))
       :qid l_quant_interp_dad73d6b1fb9f97d0f86e32e26ac67e8.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_28037b762c4d6ee826b59de65aa44d47 @x1 @u0 @x2))))
    :qid l_quant_interp_dad73d6b1fb9f97d0f86e32e26ac67e8))
  :named l_quant_interp_dad73d6b1fb9f97d0f86e32e26ac67e8))
; refinement_interpretation
;;; Fact-ids: Name Prims.t2b; Namespace Prims
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Prims.fst(636,37-636,58)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0a072959e7be7be61159772bf968ea07 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Prims.fst(636,47-636,55); use=Prims.fst(636,47-636,55)
      (iff
       ;; def=Prims.fst(636,38-636,39); use=Prims.fst(636,47-636,48)
       (BoxBool_proj_0 @x1)
       ;; def=Prims.fst(636,21-636,22); use=Prims.fst(636,54-636,55)
       (Valid
        ;; def=Prims.fst(636,21-636,22); use=Prims.fst(636,54-636,55)
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0a072959e7be7be61159772bf968ea07 @x2)))
    :qid refinement_interpretation_Tm_refine_0a072959e7be7be61159772bf968ea07))
  :named refinement_interpretation_Tm_refine_0a072959e7be7be61159772bf968ea07))
; refinement_interpretation
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf_aux; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(57,28-57,50); use=FStar.LexicographicOrdering.fst(57,28-57,50)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(57,33-57,49)
      (Valid
       ;; def=FStar.LexicographicOrdering.fst(57,33-57,49); use=FStar.LexicographicOrdering.fst(57,33-57,49)
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.ReflexiveTransitiveClosure.closure@tok @u2) @x3) @x4) @x1)
        @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3))
  :named refinement_interpretation_Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3))
; refinement kinding
;;; Fact-ids: Name Prims.t2b; Namespace Prims
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Prims.fst(636,37-636,58)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0a072959e7be7be61159772bf968ea07))
  :named refinement_kinding_Tm_refine_0a072959e7be7be61159772bf968ea07))
; refinement kinding
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf_aux; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(57,28-57,50); use=FStar.LexicographicOrdering.fst(57,28-57,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3))
  :named refinement_kinding_Tm_refine_b344e635972df45b5f6dcb6ee7f62ab3))
; Name-token correspondence
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf_aux; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
    (forall
      ((@x2 Term)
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
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t_wf_aux@tok @u0 @u1) @x2) @x3)
                @x4)
               @x5)
              @x6)
             @x7)
            @x8)
           @x9)
          @x10)
         @x11)
        @x12)
       (FStar.LexicographicOrdering.lex_t_wf_aux
        @u0
        @u1
        @x2
        @x3
        @x4
        @x5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t_wf_aux@tok @u0 @u1) @x2) @x3)
                 @x4)
                @x5)
               @x6)
              @x7)
             @x8)
            @x9)
           @x10)
          @x11)
         @x12))
      :pattern
       ((FStar.LexicographicOrdering.lex_t_wf_aux
         @u0
         @u1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12))
      :qid token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux.1))
    :pattern ((FStar.LexicographicOrdering.lex_t_wf_aux@tok @u0 @u1))
    :qid token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux))
  :named token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf_aux; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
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
     (@x13 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
      (HasType @x5 (FStar.WellFounded.binrel @u1 @x3))
      (HasType @x6 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x3 @u2 @x4 @u1))
      (HasType @x7 @x3)
      (HasType @x8 (FStar.WellFounded.acc @u1 @x3 @x5 @x7))
      (HasType @x9 (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u1 @x3 @x5 @x7 @u2 @x4 @x6))
      (HasType @x10 (ApplyTT @x4 @x7))
      (HasType @x11 (FStar.WellFounded.acc @u2 (ApplyTT @x4 @x7) (ApplyTT @x6 @x7) @x10))
      (HasType
       @x12
       (Prims.dtuple2 @u1 @u2 @x3 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4)))
      (HasType
       @x13
       (Prims.squash
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t@tok @u1 @u2) @x3) @x4) @x5)
           @x6)
          @x12)
         (Prims.Mkdtuple2
          @u1
          @u2
          @x3
          (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4)
          @x7
          @x10)))))
     (HasType
      (FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented
       @u0
       @u1
       @u2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13)
      (FStar.WellFounded.acc
       (U_max @u2 @u1)
       (Prims.dtuple2 @u1 @u2 @x3 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x3 @u2 @u1 @x4))
       (FStar.LexicographicOrdering.lex_t @u1 @u2 @x3 @x4 @x5 @x6)
       @x12)))
    :pattern
     ((FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented
       @u0
       @u1
       @u2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13))
    :qid token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented))
  :named token_correspondence_FStar.LexicographicOrdering.lex_t_wf_aux.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(99,4-99,12); use=FStar.LexicographicOrdering.fst(99,4-99,12)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (FStar.WellFounded.binrel @u0 @x2))
      (HasType @x5 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x2 @u1 @x3 @u0))
      (HasType @x6 (FStar.WellFounded.well_founded @u0 @x2 @x4))
      (HasType @x7 (Tm_arrow_5dbc3dfa5b57e1572d5d420104425158 @x2 @u1 @x3 @x5 @u0)))
     (HasType
      (FStar.LexicographicOrdering.lex_t_wf @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
      (FStar.WellFounded.well_founded
       (U_max @u1 @u0)
       (Prims.dtuple2 @u0 @u1 @x2 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x2 @u1 @u0 @x3))
       (FStar.LexicographicOrdering.lex_t @u0 @u1 @x2 @x3 @x4 @x5))))
    :pattern ((FStar.LexicographicOrdering.lex_t_wf @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_FStar.LexicographicOrdering.lex_t_wf))
  :named typing_FStar.LexicographicOrdering.lex_t_wf))
; free var typing
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf_aux; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(51,8-51,20); use=FStar.LexicographicOrdering.fst(51,8-51,20)
  (forall
    ((@u0 Universe)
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
     (@x11 Term)
     (@x12 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (FStar.WellFounded.binrel @u0 @x2))
      (HasType @x5 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x2 @u1 @x3 @u0))
      (HasType @x6 @x2)
      (HasType @x7 (FStar.WellFounded.acc @u0 @x2 @x4 @x6))
      (HasType @x8 (Tm_arrow_9f6f8eeee0240b7fdb7a575b0e1cd8e7 @u0 @x2 @x4 @x6 @u1 @x3 @x5))
      (HasType @x9 (ApplyTT @x3 @x6))
      (HasType @x10 (FStar.WellFounded.acc @u1 (ApplyTT @x3 @x6) (ApplyTT @x5 @x6) @x9))
      (HasType
       @x11
       (Prims.dtuple2 @u0 @u1 @x2 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x2 @u1 @u0 @x3)))
      (HasType
       @x12
       (Prims.squash
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t@tok @u0 @u1) @x2) @x3) @x4)
           @x5)
          @x11)
         (Prims.Mkdtuple2
          @u0
          @u1
          @x2
          (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x2 @u1 @u0 @x3)
          @x6
          @x9)))))
     (HasType
      (FStar.LexicographicOrdering.lex_t_wf_aux
       @u0
       @u1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12)
      (FStar.WellFounded.acc
       (U_max @u1 @u0)
       (Prims.dtuple2 @u0 @u1 @x2 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x2 @u1 @u0 @x3))
       (FStar.LexicographicOrdering.lex_t @u0 @u1 @x2 @x3 @x4 @x5)
       @x11)))
    :pattern
     ((FStar.LexicographicOrdering.lex_t_wf_aux
       @u0
       @u1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12))
    :qid typing_FStar.LexicographicOrdering.lex_t_wf_aux))
  :named typing_FStar.LexicographicOrdering.lex_t_wf_aux))
; free var typing
;;; Fact-ids: Name FStar.Nonempty.nonempty; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(18,4-18,12); use=FStar.Nonempty.fsti(18,4-18,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Nonempty.nonempty @u0 @x1) Prims.prop))
    :pattern ((FStar.Nonempty.nonempty @u0 @x1))
    :qid typing_FStar.Nonempty.nonempty))
  :named typing_FStar.Nonempty.nonempty))
; free var typing
;;; Fact-ids: Name FStar.WellFounded.is_well_founded; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(64,4-64,19); use=FStar.WellFounded.fst(64,4-64,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.WellFounded.binrel @u0 @x1)))
     (HasType (FStar.WellFounded.is_well_founded @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.WellFounded.is_well_founded @u0 @x1 @x2))
    :qid typing_FStar.WellFounded.is_well_founded))
  :named typing_FStar.WellFounded.is_well_founded))
; free var typing
;;; Fact-ids: Name Prims.t2b; Namespace Prims
(assert
 (! ;; def=Prims.fst(636,16-636,19); use=Prims.fst(636,16-636,19)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.prop)
     (HasType (Prims.t2b @x0) (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0)))
    :pattern ((Prims.t2b @x0))
    :qid typing_Prims.t2b))
  :named typing_Prims.t2b))
; typing_Tm_abs_28037b762c4d6ee826b59de65aa44d47
;;; Fact-ids: Name FStar.WellFounded.is_well_founded; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(65,2-65,36); use=FStar.WellFounded.fst(65,2-65,36)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_28037b762c4d6ee826b59de65aa44d47 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_28037b762c4d6ee826b59de65aa44d47 @x0 @u1 @x2))
    :qid typing_Tm_abs_28037b762c4d6ee826b59de65aa44d47))
  :named typing_Tm_abs_28037b762c4d6ee826b59de65aa44d47))
; typing_Tm_abs_8fac268fb13499c598880030ae85feef
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_wf; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(100,20-100,72); use=FStar.LexicographicOrdering.fst(100,20-100,72)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_abs_8fac268fb13499c598880030ae85feef @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_arrow_b6dcfbd9caae790709bd045ea1abc388 @u0 @u1 @x2 @x3 @x4 @x5))
    :pattern ((Tm_abs_8fac268fb13499c598880030ae85feef @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_Tm_abs_8fac268fb13499c598880030ae85feef))
  :named typing_Tm_abs_8fac268fb13499c598880030ae85feef))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
; universe local constant
(declare-fun b () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)













; Encoding query formula : forall (a: Type)
;   (b: (_: a -> Type))
;   (r_a: FStar.WellFounded.binrel a)
;   (r_b: (x: a -> FStar.WellFounded.binrel (b x)))
;   (wf_a: FStar.WellFounded.well_founded r_a)
;   (wf_b: (x: a -> FStar.WellFounded.well_founded (r_b x))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.WellFounded.is_well_founded (FStar.LexicographicOrdering.lex_t r_a r_b) ==>
;         p pure_result) ==>
;     (forall (return_val: Type).
;         return_val == x: a & b x ==>
;         (forall (return_val: FStar.WellFounded.binrel (x: a & b x)).
;             return_val == FStar.LexicographicOrdering.lex_t r_a r_b ==>
;             (forall (return_val:
;                 FStar.WellFounded.well_founded (FStar.LexicographicOrdering.lex_t r_a r_b)).
;                 return_val == FStar.LexicographicOrdering.lex_t_wf wf_a wf_b ==>
;                 (forall (pure_result: Prims.unit).
;                     FStar.WellFounded.is_well_founded (FStar.LexicographicOrdering.lex_t r_a r_b) ==>
;                     p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lex_wf’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 b a))
       (HasType @x2 (FStar.WellFounded.binrel a @x0))
       (HasType @x3 (Tm_arrow_bb074318a2006f6490fd85adc80d67dd @x0 b @x1 a))
       (HasType @x4 (FStar.WellFounded.well_founded a @x0 @x2))
       (HasType @x5 (Tm_arrow_5dbc3dfa5b57e1572d5d420104425158 @x0 b @x1 @x3 a)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.LexicographicOrdering.fsti(76,4-76,56)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.LexicographicOrdering.fsti(75,10-75,43); use=FStar.LexicographicOrdering.fsti(76,4-76,56)
              (or
               label_2
               ;; def=FStar.LexicographicOrdering.fsti(75,10-75,43); use=FStar.LexicographicOrdering.fsti(76,4-76,56)
               (Valid
                ;; def=FStar.LexicographicOrdering.fsti(75,10-75,43); use=FStar.LexicographicOrdering.fsti(76,4-76,56)
                (FStar.WellFounded.is_well_founded
                 (U_max a b)
                 (Prims.dtuple2 a b @x0 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x0 b a @x1))
                 (FStar.LexicographicOrdering.lex_t a b @x0 @x1 @x2 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.LexicographicOrdering.fsti(76,4-76,56)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.LexicographicOrdering.fsti(76,4-76,56)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.LexicographicOrdering.fsti(76,4-76,56)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.LexicographicOrdering.fsti(76,4-76,56)
               (ApplyTT @x6 @x7)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=FStar.LexicographicOrdering.fsti(76,4-76,56)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 (Tm_type (U_max a b)))
             ;; def=Prims.fst(322,26-322,41); use=FStar.LexicographicOrdering.fsti(76,4-76,56)
             (= @x7 (Prims.dtuple2 a b @x0 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x0 b a @x1))))
            ;; def=Prims.fst(322,2-322,58); use=FStar.LexicographicOrdering.fsti(76,4-76,56)
            (forall ((@x8 Term))
             (! (implies
               (and
                (HasType
                 @x8
                 (FStar.WellFounded.binrel
                  (U_max a b)
                  (Prims.dtuple2 a b @x0 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x0 b a @x1))))
                ;; def=Prims.fst(322,26-322,41); use=FStar.LexicographicOrdering.fsti(76,4-76,56)
                (= @x8 (FStar.LexicographicOrdering.lex_t a b @x0 @x1 @x2 @x3)))
               ;; def=Prims.fst(322,2-322,58); use=FStar.LexicographicOrdering.fsti(76,4-76,56)
               (forall ((@x9 Term))
                (! (implies
                  (and
                   (HasType
                    @x9
                    (FStar.WellFounded.well_founded
                     (U_max a b)
                     (Prims.dtuple2 a b @x0 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x0 b a @x1))
                     (FStar.LexicographicOrdering.lex_t a b @x0 @x1 @x2 @x3)))
                   ;; def=Prims.fst(322,26-322,41); use=FStar.LexicographicOrdering.fsti(76,4-76,56)
                   (= @x9 (FStar.LexicographicOrdering.lex_t_wf a b @x0 @x1 @x2 @x3 @x4 @x5)))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.LexicographicOrdering.fsti(76,4-76,35)
                  (forall ((@x10 Term))
                   (! (implies
                     (and
                      (HasType @x10 Prims.unit)
                      ;; def=FStar.WellFounded.fst(113,10-113,29); use=FStar.LexicographicOrdering.fsti(76,4-76,35)
                      (Valid
                       ;; def=FStar.WellFounded.fst(113,10-113,29); use=FStar.LexicographicOrdering.fsti(76,4-76,35)
                       (FStar.WellFounded.is_well_founded
                        (U_max a b)
                        (Prims.dtuple2 a b @x0 (Tm_abs_3f50da4b38a19e293e2a81e2eb5a8d93 @x0 b a @x1))
                        (FStar.LexicographicOrdering.lex_t a b @x0 @x1 @x2 @x3))))
                     ;; def=Prims.fst(409,83-409,96); use=FStar.LexicographicOrdering.fsti(76,4-76,35)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.LexicographicOrdering.fsti(76,4-76,35)
                      (ApplyTT @x6 @x10)))
                    :qid @query.6)))
                 :qid @query.5)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.LexicographicOrdering.lex_wf, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.LexicographicOrdering.lex_t_non_dep (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.LexicographicOrdering.lex_t_non_dep@tok (Universe Universe) Term)
(declare-fun FStar.LexicographicOrdering.tuple_to_dep_tuple (Universe Universe Term Term Term) Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___1
 (Universe Universe Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Pervasives.Native.fst (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.Native.snd (Universe Universe Term Term Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun Tm_abs_0654499b1a85a68715503809fa728cec (Universe Universe Term Term Term Term) Term)
(declare-fun Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b (Term Universe Universe Term) Term)
(declare-fun Tm_abs_eadeb07055ec0833621624ca0ebde66c (Term Universe Term Universe Term) Term)
; _: a -> binrel b
(declare-fun Tm_arrow_61c65ab1b9d6c9420ea86644fe6feaff (Term Universe Term Universe) Term)
; r_a: binrel a -> r_b: binrel b -> binrel (a & b)
(declare-fun Tm_arrow_bd37c41838944a8a95cdb8c18e7a97f0 (Universe Universe) Term)
; x: a & b -> y: a & b -> prop
(declare-fun Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d (Universe Universe Term Term) Term)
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
; kick_partial_app
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_non_dep; Namespace FStar.LexicographicOrdering
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.LexicographicOrdering.lex_t @u0 @u1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t@tok @u0 @u1) @x2) @x3) @x4)
      @x5))
    :pattern ((FStar.LexicographicOrdering.lex_t @u0 @u1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_d26eacb4824df96a03125297a434b12c))
  :named @kick_partial_app_d26eacb4824df96a03125297a434b12c))
; interpretation_Tm_arrow_61c65ab1b9d6c9420ea86644fe6feaff
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_non_dep; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(52,15-103,21); use=FStar.LexicographicOrdering.fsti(105,34-109,11)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_61c65ab1b9d6c9420ea86644fe6feaff @x1 @u2 @x3 @u4))
     (and
      ;; def=FStar.LexicographicOrdering.fsti(52,15-103,21); use=FStar.LexicographicOrdering.fsti(105,34-109,11)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) (FStar.WellFounded.binrel @u2 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_61c65ab1b9d6c9420ea86644fe6feaff.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_61c65ab1b9d6c9420ea86644fe6feaff @x1 @u2 @x3 @u4)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_61c65ab1b9d6c9420ea86644fe6feaff))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_61c65ab1b9d6c9420ea86644fe6feaff))
; interpretation_Tm_arrow_bd37c41838944a8a95cdb8c18e7a97f0
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_non_dep; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(103,22-107,30); use=FStar.LexicographicOrdering.fsti(103,22-107,30)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_bd37c41838944a8a95cdb8c18e7a97f0 @u1 @u2))
     (and
      ;; def=FStar.LexicographicOrdering.fsti(103,22-107,30); use=FStar.LexicographicOrdering.fsti(103,22-107,30)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x6 (FStar.WellFounded.binrel @u2 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)
          (FStar.WellFounded.binrel (U_max @u2 @u1) (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_bd37c41838944a8a95cdb8c18e7a97f0.1))
      (IsTotFun @x0)
      ;; def=FStar.LexicographicOrdering.fsti(103,22-107,30); use=FStar.LexicographicOrdering.fsti(103,22-107,30)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_bd37c41838944a8a95cdb8c18e7a97f0.2))
      ;; def=FStar.LexicographicOrdering.fsti(103,22-107,30); use=FStar.LexicographicOrdering.fsti(103,22-107,30)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_bd37c41838944a8a95cdb8c18e7a97f0.3))
      ;; def=FStar.LexicographicOrdering.fsti(103,22-107,30); use=FStar.LexicographicOrdering.fsti(103,22-107,30)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.WellFounded.binrel @u1 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_bd37c41838944a8a95cdb8c18e7a97f0.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_bd37c41838944a8a95cdb8c18e7a97f0 @u1 @u2)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_bd37c41838944a8a95cdb8c18e7a97f0))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_bd37c41838944a8a95cdb8c18e7a97f0))
; interpretation_Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_non_dep; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(107,23-107,30); use=FStar.LexicographicOrdering.fsti(107,23-107,30)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d @u1 @u2 @x3 @x4))
     (and
      ;; def=FStar.LexicographicOrdering.fsti(107,23-107,30); use=FStar.LexicographicOrdering.fsti(107,23-107,30)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))
          (HasType @x6 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d.1))
      (IsTotFun @x0)
      ;; def=FStar.LexicographicOrdering.fsti(107,23-107,30); use=FStar.LexicographicOrdering.fsti(107,23-107,30)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))
         (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d @u1 @u2 @x3 @x4)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d))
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
; Equation for FStar.LexicographicOrdering.lex_t_non_dep
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_non_dep; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(103,4-103,17); use=FStar.LexicographicOrdering.fsti(103,4-103,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.LexicographicOrdering.lex_t_non_dep @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_abs_0654499b1a85a68715503809fa728cec @u0 @u1 @x2 @x3 @x4 @x5))
    :pattern ((FStar.LexicographicOrdering.lex_t_non_dep @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.LexicographicOrdering.lex_t_non_dep))
  :named equation_FStar.LexicographicOrdering.lex_t_non_dep))
; Equation for FStar.LexicographicOrdering.tuple_to_dep_tuple
;;; Fact-ids: Name FStar.LexicographicOrdering.tuple_to_dep_tuple; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(96,4-96,22); use=FStar.LexicographicOrdering.fsti(96,4-96,22)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.LexicographicOrdering.tuple_to_dep_tuple @u0 @u1 @x2 @x3 @x4)
     (Prims.Mkdtuple2
      @u0
      @u1
      @x2
      (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x2 @u1 @u0 @x3)
      (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4)
      (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.LexicographicOrdering.tuple_to_dep_tuple @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.LexicographicOrdering.tuple_to_dep_tuple))
  :named equation_FStar.LexicographicOrdering.tuple_to_dep_tuple))
; Equation for FStar.Pervasives.Native.fst
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.Native.fst))
  :named equation_FStar.Pervasives.Native.fst))
; Equation for FStar.Pervasives.Native.snd
;;; Fact-ids: Name FStar.Pervasives.Native.snd; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(58,4-58,7); use=FStar.Pervasives.Native.fst(58,4-58,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.Native.snd))
  :named equation_FStar.Pervasives.Native.snd))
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
; function token typing
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_non_dep; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(103,4-103,17); use=FStar.LexicographicOrdering.fsti(103,4-103,17)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.LexicographicOrdering.lex_t_non_dep@tok @u0 @u1)
     (Tm_arrow_bd37c41838944a8a95cdb8c18e7a97f0 @u0 @u1))
    :pattern ((FStar.LexicographicOrdering.lex_t_non_dep@tok @u0 @u1))
    :qid function_token_typing_FStar.LexicographicOrdering.lex_t_non_dep))
  :named function_token_typing_FStar.LexicographicOrdering.lex_t_non_dep))
; interpretation_Tm_abs_0654499b1a85a68715503809fa728cec
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_non_dep; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(109,6-109,76); use=FStar.LexicographicOrdering.fsti(109,6-109,76)
  (forall
    ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_0654499b1a85a68715503809fa728cec @u2 @u3 @x4 @x5 @x6 @x7) @x0) @x1)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.LexicographicOrdering.lex_t@tok @u2 @u3) @x4)
          (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x4 @u3 @u2 @x5))
         @x6)
        (Tm_abs_eadeb07055ec0833621624ca0ebde66c @x4 @u3 @x5 @u2 @x7))
       (FStar.LexicographicOrdering.tuple_to_dep_tuple @u2 @u3 @x4 @x5 @x0))
      (FStar.LexicographicOrdering.tuple_to_dep_tuple @u2 @u3 @x4 @x5 @x1)))
    :pattern
     ((ApplyTT (ApplyTT (Tm_abs_0654499b1a85a68715503809fa728cec @u2 @u3 @x4 @x5 @x6 @x7) @x0) @x1))
    :qid interpretation_Tm_abs_0654499b1a85a68715503809fa728cec))
  :named interpretation_Tm_abs_0654499b1a85a68715503809fa728cec))
; interpretation_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b
;;; Fact-ids: Name FStar.LexicographicOrdering.tuple_to_dep_tuple; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(96,28-96,29); use=FStar.LexicographicOrdering.fsti(96,68-96,69)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (= (ApplyTT (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x1 @u2 @u3 @x4) @x0) @x4)
    :pattern ((ApplyTT (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x1 @u2 @u3 @x4) @x0))
    :qid interpretation_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b))
  :named interpretation_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b))
; interpretation_Tm_abs_eadeb07055ec0833621624ca0ebde66c
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_non_dep; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(106,19-106,22); use=FStar.LexicographicOrdering.fsti(109,26-109,29)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe) (@x5 Term))
   (! (= (ApplyTT (Tm_abs_eadeb07055ec0833621624ca0ebde66c @x1 @u2 @x3 @u4 @x5) @x0) @x5)
    :pattern ((ApplyTT (Tm_abs_eadeb07055ec0833621624ca0ebde66c @x1 @u2 @x3 @u4 @x5) @x0))
    :qid interpretation_Tm_abs_eadeb07055ec0833621624ca0ebde66c))
  :named interpretation_Tm_abs_eadeb07055ec0833621624ca0ebde66c))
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
; kinding_Tm_arrow_61c65ab1b9d6c9420ea86644fe6feaff
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_non_dep; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(52,15-103,21); use=FStar.LexicographicOrdering.fsti(105,34-109,11)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_61c65ab1b9d6c9420ea86644fe6feaff @x0 @u1 @x2 @u3) (Tm_type (U_max @u1 @u3)))
    :pattern
     ((HasType (Tm_arrow_61c65ab1b9d6c9420ea86644fe6feaff @x0 @u1 @x2 @u3) (Tm_type (U_max @u1 @u3))))
    :qid kinding_Tm_arrow_61c65ab1b9d6c9420ea86644fe6feaff))
  :named kinding_Tm_arrow_61c65ab1b9d6c9420ea86644fe6feaff))
; kinding_Tm_arrow_bd37c41838944a8a95cdb8c18e7a97f0
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_non_dep; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(103,22-107,30); use=FStar.LexicographicOrdering.fsti(103,22-107,30)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_bd37c41838944a8a95cdb8c18e7a97f0 @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_bd37c41838944a8a95cdb8c18e7a97f0 @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_bd37c41838944a8a95cdb8c18e7a97f0))
  :named kinding_Tm_arrow_bd37c41838944a8a95cdb8c18e7a97f0))
; kinding_Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_non_dep; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(107,23-107,30); use=FStar.LexicographicOrdering.fsti(107,23-107,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d))
  :named kinding_Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d))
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
; Name-token correspondence
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_non_dep; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(103,4-103,17); use=FStar.LexicographicOrdering.fsti(103,4-103,17)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.LexicographicOrdering.fsti(103,4-103,17); use=FStar.LexicographicOrdering.fsti(103,4-103,17)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t_non_dep@tok @u0 @u1) @x2) @x3)
         @x4)
        @x5)
       (FStar.LexicographicOrdering.lex_t_non_dep @u0 @u1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t_non_dep@tok @u0 @u1) @x2) @x3)
          @x4)
         @x5))
      :pattern ((FStar.LexicographicOrdering.lex_t_non_dep @u0 @u1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_FStar.LexicographicOrdering.lex_t_non_dep.1))
    :pattern ((FStar.LexicographicOrdering.lex_t_non_dep@tok @u0 @u1))
    :qid token_correspondence_FStar.LexicographicOrdering.lex_t_non_dep))
  :named token_correspondence_FStar.LexicographicOrdering.lex_t_non_dep))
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
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_non_dep; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(103,4-103,17); use=FStar.LexicographicOrdering.fsti(103,4-103,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.WellFounded.binrel @u0 @x2))
      (HasType @x5 (FStar.WellFounded.binrel @u1 @x3)))
     (HasType
      (FStar.LexicographicOrdering.lex_t_non_dep @u0 @u1 @x2 @x3 @x4 @x5)
      (FStar.WellFounded.binrel (U_max @u1 @u0) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))))
    :pattern ((FStar.LexicographicOrdering.lex_t_non_dep @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.LexicographicOrdering.lex_t_non_dep))
  :named typing_FStar.LexicographicOrdering.lex_t_non_dep))
; free var typing
;;; Fact-ids: Name FStar.LexicographicOrdering.tuple_to_dep_tuple; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(96,4-96,22); use=FStar.LexicographicOrdering.fsti(96,4-96,22)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType
      (FStar.LexicographicOrdering.tuple_to_dep_tuple @u0 @u1 @x2 @x3 @x4)
      (Prims.dtuple2 @u0 @u1 @x2 (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x2 @u1 @u0 @x3))))
    :pattern ((FStar.LexicographicOrdering.tuple_to_dep_tuple @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.LexicographicOrdering.tuple_to_dep_tuple))
  :named typing_FStar.LexicographicOrdering.tuple_to_dep_tuple))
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
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.fst))
  :named typing_FStar.Pervasives.Native.fst))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.snd; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(58,4-58,7); use=FStar.Pervasives.Native.fst(58,4-58,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4) @x3))
    :pattern ((FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.snd))
  :named typing_FStar.Pervasives.Native.snd))
; typing_Tm_abs_0654499b1a85a68715503809fa728cec
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_non_dep; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(109,6-109,76); use=FStar.LexicographicOrdering.fsti(109,6-109,76)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_0654499b1a85a68715503809fa728cec @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d @u0 @u1 @x2 @x3))
    :pattern ((Tm_abs_0654499b1a85a68715503809fa728cec @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_0654499b1a85a68715503809fa728cec))
  :named typing_Tm_abs_0654499b1a85a68715503809fa728cec))
; typing_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b
;;; Fact-ids: Name FStar.LexicographicOrdering.tuple_to_dep_tuple; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(96,28-96,29); use=FStar.LexicographicOrdering.fsti(96,68-96,69)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term))
   (! (HasType
     (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 @u1 @u2 @x3)
     (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 @u1 @u2))
    :pattern ((Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 @u1 @u2 @x3))
    :qid typing_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b))
  :named typing_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b))
; typing_Tm_abs_eadeb07055ec0833621624ca0ebde66c
;;; Fact-ids: Name FStar.LexicographicOrdering.lex_t_non_dep; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(106,19-106,22); use=FStar.LexicographicOrdering.fsti(109,26-109,29)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (HasType
     (Tm_abs_eadeb07055ec0833621624ca0ebde66c @x0 @u1 @x2 @u3 @x4)
     (Tm_arrow_61c65ab1b9d6c9420ea86644fe6feaff @x0 @u1 @x2 @u3))
    :pattern ((Tm_abs_eadeb07055ec0833621624ca0ebde66c @x0 @u1 @x2 @u3 @x4))
    :qid typing_Tm_abs_eadeb07055ec0833621624ca0ebde66c))
  :named typing_Tm_abs_eadeb07055ec0833621624ca0ebde66c))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
; universe local constant
(declare-fun b () Universe)
(declare-fun label_1 () Bool)
























(declare-fun
 Tm_refine_707b7b031388712ecd81609da8fbab56
 (Universe Universe Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(103,29-110,60); use=FStar.LexicographicOrdering.fst(103,29-110,60)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (HasType
     (Tm_refine_707b7b031388712ecd81609da8fbab56 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_707b7b031388712ecd81609da8fbab56 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_707b7b031388712ecd81609da8fbab56))
  :named refinement_kinding_Tm_refine_707b7b031388712ecd81609da8fbab56))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(103,29-110,60); use=FStar.LexicographicOrdering.fst(103,29-110,60)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_707b7b031388712ecd81609da8fbab56 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.WellFounded.acc
        (U_max @u2 @u3)
        (Prims.dtuple2 @u2 @u3 @x4 (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x4 @u3 @u2 @x5))
        (FStar.LexicographicOrdering.lex_t
         @u2
         @u3
         @x4
         (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x4 @u3 @u2 @x5)
         @x6
         (Tm_abs_eadeb07055ec0833621624ca0ebde66c @x4 @u3 @x5 @u2 @x7))
        (FStar.LexicographicOrdering.tuple_to_dep_tuple @u2 @u3 @x4 @x5 @x8)))
      ;; def=FStar.LexicographicOrdering.fst(106,5-110,60); use=FStar.LexicographicOrdering.fst(106,5-110,60)
      ;; def=FStar.LexicographicOrdering.fst(106,5-110,60); use=FStar.LexicographicOrdering.fst(106,5-110,60)
      (Valid
       ;; def=FStar.LexicographicOrdering.fst(106,5-110,60); use=FStar.LexicographicOrdering.fst(106,5-110,60)
       (Prims.precedes
        (U_max @u2 @u3)
        (U_max @u2 @u3)
        (FStar.WellFounded.acc
         (U_max @u2 @u3)
         (Prims.dtuple2 @u2 @u3 @x4 (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x4 @u3 @u2 @x5))
         (FStar.LexicographicOrdering.lex_t
          @u2
          @u3
          @x4
          (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x4 @u3 @u2 @x5)
          @x6
          (Tm_abs_eadeb07055ec0833621624ca0ebde66c @x4 @u3 @x5 @u2 @x7))
         (FStar.LexicographicOrdering.tuple_to_dep_tuple @u2 @u3 @x4 @x5 @x8))
        (FStar.WellFounded.acc
         (U_max @u2 @u3)
         (Prims.dtuple2 @u2 @u3 @x4 (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x4 @u3 @u2 @x5))
         (FStar.LexicographicOrdering.lex_t
          @u2
          @u3
          @x4
          (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x4 @u3 @u2 @x5)
          @x6
          (Tm_abs_eadeb07055ec0833621624ca0ebde66c @x4 @u3 @x5 @u2 @x7))
         (FStar.LexicographicOrdering.tuple_to_dep_tuple @u2 @u3 @x4 @x5 @x9))
        @x1
        @x10))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_707b7b031388712ecd81609da8fbab56 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
    :qid refinement_interpretation_Tm_refine_707b7b031388712ecd81609da8fbab56))
  :named refinement_interpretation_Tm_refine_707b7b031388712ecd81609da8fbab56))
; haseq for Tm_refine_707b7b031388712ecd81609da8fbab56
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(103,29-110,60); use=FStar.LexicographicOrdering.fst(103,29-110,60)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max @u0 @u1)
       (Tm_refine_707b7b031388712ecd81609da8fbab56 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u1)
       (FStar.WellFounded.acc
        (U_max @u0 @u1)
        (Prims.dtuple2 @u0 @u1 @x2 (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x2 @u1 @u0 @x3))
        (FStar.LexicographicOrdering.lex_t
         @u0
         @u1
         @x2
         (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x2 @u1 @u0 @x3)
         @x4
         (Tm_abs_eadeb07055ec0833621624ca0ebde66c @x2 @u1 @x3 @u0 @x5))
        (FStar.LexicographicOrdering.tuple_to_dep_tuple @u0 @u1 @x2 @x3 @x6)))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max @u0 @u1)
        (Tm_refine_707b7b031388712ecd81609da8fbab56 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))))
    :qid haseqTm_refine_707b7b031388712ecd81609da8fbab56))
  :named haseqTm_refine_707b7b031388712ecd81609da8fbab56))
; t: a & b -> p: acc (lex_t r_a (fun _ -> r_b)) (tuple_to_dep_tuple t) {p << p}   -> Tot (acc (lex_t_non_dep r_a r_b) t)
(declare-fun
 Tm_arrow_2d3bc5c7887ab8991949d5935f2e8aef
 (Universe Universe Term Term Term Term Term Term)
 Term)
; kinding_Tm_arrow_2d3bc5c7887ab8991949d5935f2e8aef
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(103,21-110,60); use=FStar.LexicographicOrdering.fst(103,21-110,60)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_arrow_2d3bc5c7887ab8991949d5935f2e8aef @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_arrow_2d3bc5c7887ab8991949d5935f2e8aef @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_2d3bc5c7887ab8991949d5935f2e8aef))
  :named kinding_Tm_arrow_2d3bc5c7887ab8991949d5935f2e8aef))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(103,21-110,60); use=FStar.LexicographicOrdering.fst(103,21-110,60)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_2d3bc5c7887ab8991949d5935f2e8aef @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_2d3bc5c7887ab8991949d5935f2e8aef @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid FStar.LexicographicOrdering_pre_typing_Tm_arrow_2d3bc5c7887ab8991949d5935f2e8aef))
  :named FStar.LexicographicOrdering_pre_typing_Tm_arrow_2d3bc5c7887ab8991949d5935f2e8aef))
; interpretation_Tm_arrow_2d3bc5c7887ab8991949d5935f2e8aef
;;; Fact-ids: 
(assert
 (! ;; def=FStar.LexicographicOrdering.fst(103,21-110,60); use=FStar.LexicographicOrdering.fst(103,21-110,60)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2d3bc5c7887ab8991949d5935f2e8aef @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     (and
      ;; def=FStar.LexicographicOrdering.fst(103,21-110,60); use=FStar.LexicographicOrdering.fst(103,21-110,60)
      (forall ((@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x9 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))
          (HasType
           @x10
           (Tm_refine_707b7b031388712ecd81609da8fbab56 @u1 @u2 @x3 @x4 @x5 @x6 @x9 @x7 @x8)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x9) @x10)
          (FStar.WellFounded.acc
           (U_max @u1 @u2)
           (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)
           (FStar.LexicographicOrdering.lex_t_non_dep @u1 @u2 @x3 @x4 @x5 @x6)
           @x9)))
        :pattern ((ApplyTT (ApplyTT @x0 @x9) @x10))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_2d3bc5c7887ab8991949d5935f2e8aef.1))
      (IsTotFun @x0)
      ;; def=FStar.LexicographicOrdering.fst(103,21-110,60); use=FStar.LexicographicOrdering.fst(103,21-110,60)
      (forall ((@x9 Term))
       (! (implies
         (HasType @x9 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))
         (IsTotFun (ApplyTT @x0 @x9)))
        :pattern ((ApplyTT @x0 @x9))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_2d3bc5c7887ab8991949d5935f2e8aef.2))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_2d3bc5c7887ab8991949d5935f2e8aef @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_2d3bc5c7887ab8991949d5935f2e8aef))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_2d3bc5c7887ab8991949d5935f2e8aef))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.LexicographicOrdering.lex_t_non_dep @u0 @u1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t_non_dep@tok @u0 @u1) @x2) @x3)
       @x4)
      @x5))
    :pattern ((FStar.LexicographicOrdering.lex_t_non_dep @u0 @u1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_842932160d491aadab5ccbd3da737321))
  :named @kick_partial_app_842932160d491aadab5ccbd3da737321))






; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.LexicographicOrdering.lex_t @u0 @u1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t@tok @u0 @u1) @x2) @x3) @x4)
      @x5))
    :pattern ((FStar.LexicographicOrdering.lex_t @u0 @u1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_a0270348cf9c9a9685ca01b74dacff5f))
  :named @kick_partial_app_a0270348cf9c9a9685ca01b74dacff5f))






; y: x: a & b -> _: squash (lex_t r_a (fun _ -> r_b) y (tuple_to_dep_tuple t))   -> acc (lex_t r_a (fun _ -> r_b)) y
(declare-fun
 Tm_arrow_1e0433d57d7b50d3a7a25c5c360fe045
 (Universe Universe Term Term Term Term Term)
 Term)
; kinding_Tm_arrow_1e0433d57d7b50d3a7a25c5c360fe045
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(109,12-109,20)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_arrow_1e0433d57d7b50d3a7a25c5c360fe045 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_arrow_1e0433d57d7b50d3a7a25c5c360fe045 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_1e0433d57d7b50d3a7a25c5c360fe045))
  :named kinding_Tm_arrow_1e0433d57d7b50d3a7a25c5c360fe045))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(109,12-109,20)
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
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_1e0433d57d7b50d3a7a25c5c360fe045 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_1e0433d57d7b50d3a7a25c5c360fe045 @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid FStar.LexicographicOrdering_pre_typing_Tm_arrow_1e0433d57d7b50d3a7a25c5c360fe045))
  :named FStar.LexicographicOrdering_pre_typing_Tm_arrow_1e0433d57d7b50d3a7a25c5c360fe045))
; interpretation_Tm_arrow_1e0433d57d7b50d3a7a25c5c360fe045
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(109,12-109,20)
  (forall
    ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1e0433d57d7b50d3a7a25c5c360fe045 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(109,12-109,20)
      (forall ((@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType
           @x8
           (Prims.dtuple2 @u1 @u2 @x3 (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x3 @u2 @u1 @x4)))
          (HasType
           @x9
           (Prims.squash
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT (FStar.LexicographicOrdering.lex_t@tok @u1 @u2) @x3)
                 (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x3 @u2 @u1 @x4))
                @x5)
               (Tm_abs_eadeb07055ec0833621624ca0ebde66c @x3 @u2 @x4 @u1 @x6))
              @x8)
             (FStar.LexicographicOrdering.tuple_to_dep_tuple @u1 @u2 @x3 @x4 @x7)))))
         (HasType
          (ApplyTT (ApplyTT @x0 @x8) @x9)
          (FStar.WellFounded.acc
           (U_max @u1 @u2)
           (Prims.dtuple2 @u1 @u2 @x3 (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x3 @u2 @u1 @x4))
           (FStar.LexicographicOrdering.lex_t
            @u1
            @u2
            @x3
            (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x3 @u2 @u1 @x4)
            @x5
            (Tm_abs_eadeb07055ec0833621624ca0ebde66c @x3 @u2 @x4 @u1 @x6))
           @x8)))
        :pattern ((ApplyTT (ApplyTT @x0 @x8) @x9))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_1e0433d57d7b50d3a7a25c5c360fe045.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.LexicographicOrdering.fst(109,12-109,20)
      (forall ((@x8 Term))
       (! (implies
         (HasType
          @x8
          (Prims.dtuple2 @u1 @u2 @x3 (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x3 @u2 @u1 @x4)))
         (IsTotFun (ApplyTT @x0 @x8)))
        :pattern ((ApplyTT @x0 @x8))
        :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_1e0433d57d7b50d3a7a25c5c360fe045.2))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_1e0433d57d7b50d3a7a25c5c360fe045 @u1 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid FStar.LexicographicOrdering_interpretation_Tm_arrow_1e0433d57d7b50d3a7a25c5c360fe045))
  :named FStar.LexicographicOrdering_interpretation_Tm_arrow_1e0433d57d7b50d3a7a25c5c360fe045))





























; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (r_a: FStar.WellFounded.binrel a)
;   (r_b: FStar.WellFounded.binrel b)
;   (wf_a: FStar.WellFounded.well_founded r_a)
;   (wf_b: FStar.WellFounded.well_founded r_b)
;   (t: a & b)
;   (p:
;   FStar.WellFounded.acc (FStar.LexicographicOrdering.lex_t r_a (fun _ -> r_b))
;     (FStar.LexicographicOrdering.tuple_to_dep_tuple t))
;   (get_acc:
;   (
;         t: a & b ->
;         p:
;           FStar.WellFounded.acc (FStar.LexicographicOrdering.lex_t r_a (fun _ -> r_b))
;             (FStar.LexicographicOrdering.tuple_to_dep_tuple t) {p << p}
;       -> Prims.Tot (FStar.WellFounded.acc (FStar.LexicographicOrdering.lex_t_non_dep r_a r_b) t))).
;   (* - Could not prove post-condition *)
;   forall (t1: a & b) (p_dep: Prims.squash (FStar.LexicographicOrdering.lex_t_non_dep r_a r_b t1 t)).
;     (* - Could not prove post-condition *)
;     forall (any_result: Prims.bool)
;       (b:
;       (
;             y: x: a & b ->
;             _:
;               Prims.squash (FStar.LexicographicOrdering.lex_t r_a
;                     (fun _ -> r_b)
;                     y
;                     (FStar.LexicographicOrdering.tuple_to_dep_tuple t))
;           -> FStar.WellFounded.acc (FStar.LexicographicOrdering.lex_t r_a (fun _ -> r_b)) y)).
;       p == FStar.WellFounded.AccIntro b ==>
;       (forall (b:
;           Prims.squash (FStar.LexicographicOrdering.lex_t r_a
;                 (fun _ -> r_b)
;                 (FStar.LexicographicOrdering.tuple_to_dep_tuple t1)
;                 (FStar.LexicographicOrdering.tuple_to_dep_tuple t)))
;           (any_result:
;           FStar.WellFounded.acc (FStar.LexicographicOrdering.lex_t r_a (fun _ -> r_b))
;             (FStar.LexicographicOrdering.tuple_to_dep_tuple t1)).
;           b (FStar.LexicographicOrdering.tuple_to_dep_tuple t1) p_dep == any_result ==>
;           b (FStar.LexicographicOrdering.tuple_to_dep_tuple t1) p_dep << p)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lex_t_non_dep_wf’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Tm_type b))
       (HasType @x2 (FStar.WellFounded.binrel a @x0))
       (HasType @x3 (FStar.WellFounded.binrel b @x1))
       (HasType @x4 (FStar.WellFounded.well_founded a @x0 @x2))
       (HasType @x5 (FStar.WellFounded.well_founded b @x1 @x3))
       (HasType @x6 (FStar.Pervasives.Native.tuple2 a b @x0 @x1))
       (HasType
        @x7
        (FStar.WellFounded.acc
         (U_max a b)
         (Prims.dtuple2 a b @x0 (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 b a @x1))
         (FStar.LexicographicOrdering.lex_t
          a
          b
          @x0
          (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 b a @x1)
          @x2
          (Tm_abs_eadeb07055ec0833621624ca0ebde66c @x0 b @x1 a @x3))
         (FStar.LexicographicOrdering.tuple_to_dep_tuple a b @x0 @x1 @x6)))
       (HasType @x8 (Tm_arrow_2d3bc5c7887ab8991949d5935f2e8aef a b @x0 @x1 @x2 @x3 @x6 @x7)))
      ;; def=FStar.LexicographicOrdering.fst(106,5-110,60); use=FStar.LexicographicOrdering.fst(106,5-110,60)
      (forall ((@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x9 (FStar.Pervasives.Native.tuple2 a b @x0 @x1))
          (HasType
           @x10
           (Prims.squash
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t_non_dep@tok a b) @x0) @x1)
                @x2)
               @x3)
              @x9)
             @x6))))
         ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(108,10-109,57)
         (forall ((@x11 Term))
          (! (implies
            (HasType @x11 Prims.bool)
            ;; def=Prims.fst(381,28-381,49); use=FStar.LexicographicOrdering.fst(108,10-109,57)
            (forall ((@x12 Term))
             (! (implies
               (and
                (HasType @x12 (Tm_arrow_1e0433d57d7b50d3a7a25c5c360fe045 a b @x0 @x1 @x2 @x3 @x6))
                ;; def=FStar.LexicographicOrdering.fst(103,29-109,22); use=FStar.LexicographicOrdering.fst(108,16-109,22)
                (=
                 @x7
                 (FStar.WellFounded.AccIntro
                  (U_max a b)
                  (Prims.dtuple2 a b @x0 (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 b a @x1))
                  (FStar.LexicographicOrdering.lex_t
                   a
                   b
                   @x0
                   (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 b a @x1)
                   @x2
                   (Tm_abs_eadeb07055ec0833621624ca0ebde66c @x0 b @x1 a @x3))
                  (FStar.LexicographicOrdering.tuple_to_dep_tuple a b @x0 @x1 @x6)
                  @x12)))
               ;; def=Prims.fst(381,28-381,49); use=FStar.LexicographicOrdering.fst(108,10-109,57)
               (forall ((@x13 Term))
                (! (implies
                  (HasType
                   @x13
                   (Prims.squash
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT (FStar.LexicographicOrdering.lex_t@tok a b) @x0)
                         (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 b a @x1))
                        @x2)
                       (Tm_abs_eadeb07055ec0833621624ca0ebde66c @x0 b @x1 a @x3))
                      (FStar.LexicographicOrdering.tuple_to_dep_tuple a b @x0 @x1 @x9))
                     (FStar.LexicographicOrdering.tuple_to_dep_tuple a b @x0 @x1 @x6))))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.LexicographicOrdering.fst(108,10-109,57)
                  (forall ((@x14 Term))
                   (! (implies
                     (and
                      (HasType
                       @x14
                       (FStar.WellFounded.acc
                        (U_max a b)
                        (Prims.dtuple2 a b @x0 (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 b a @x1))
                        (FStar.LexicographicOrdering.lex_t
                         a
                         b
                         @x0
                         (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 b a @x1)
                         @x2
                         (Tm_abs_eadeb07055ec0833621624ca0ebde66c @x0 b @x1 a @x3))
                        (FStar.LexicographicOrdering.tuple_to_dep_tuple a b @x0 @x1 @x9)))
                      ;; def=FStar.LexicographicOrdering.fst(107,10-109,57); use=FStar.LexicographicOrdering.fst(108,10-109,57)
                      (=
                       (ApplyTT
                        (ApplyTT
                         @x12
                         (FStar.LexicographicOrdering.tuple_to_dep_tuple a b @x0 @x1 @x9))
                        @x10)
                       @x14))
                     ;; def=FStar.LexicographicOrdering.fst(107,69-107,76); use=FStar.LexicographicOrdering.fst(109,26-109,57)
                     (or
                      label_1
                      ;; def=FStar.LexicographicOrdering.fst(107,69-107,76); use=FStar.LexicographicOrdering.fst(109,26-109,57)
                      (Valid
                       ;; def=FStar.LexicographicOrdering.fst(107,69-107,76); use=FStar.LexicographicOrdering.fst(109,26-109,57)
                       (Prims.precedes
                        (U_max a b)
                        (U_max a b)
                        (FStar.WellFounded.acc
                         (U_max a b)
                         (Prims.dtuple2
                          a
                          b
                          @x0
                          (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 b a @x1))
                         (FStar.LexicographicOrdering.lex_t
                          a
                          b
                          @x0
                          (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 b a @x1)
                          @x2
                          (Tm_abs_eadeb07055ec0833621624ca0ebde66c @x0 b @x1 a @x3))
                         (FStar.LexicographicOrdering.tuple_to_dep_tuple a b @x0 @x1 @x9))
                        (FStar.WellFounded.acc
                         (U_max a b)
                         (Prims.dtuple2
                          a
                          b
                          @x0
                          (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 b a @x1))
                         (FStar.LexicographicOrdering.lex_t
                          a
                          b
                          @x0
                          (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 b a @x1)
                          @x2
                          (Tm_abs_eadeb07055ec0833621624ca0ebde66c @x0 b @x1 a @x3))
                         (FStar.LexicographicOrdering.tuple_to_dep_tuple a b @x0 @x1 @x6))
                        (ApplyTT
                         (ApplyTT
                          @x12
                          (FStar.LexicographicOrdering.tuple_to_dep_tuple a b @x0 @x1 @x9))
                         @x10)
                        @x7))))
                    :qid @query.5)))
                 :qid @query.4)))
              :qid @query.3)))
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

; QUERY ID: (FStar.LexicographicOrdering.lex_t_non_dep_wf, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.LexicographicOrdering.sym (Universe Universe Term Term Term Term Term Term) Term)
; Equation for FStar.LexicographicOrdering.sym
;;; Fact-ids: Name FStar.LexicographicOrdering.sym; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(123,4-123,7); use=FStar.LexicographicOrdering.fsti(123,4-123,7)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.LexicographicOrdering.sym @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Prims.l_or
      (Prims.l_and
       (Prims.eq2
        @u1
        @x3
        (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x6)
        (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x7))
       (ApplyTT
        (ApplyTT @x4 (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x6))
        (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x7)))
      (Prims.l_and
       (Prims.eq2
        @u0
        @x2
        (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x6)
        (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x7))
       (ApplyTT
        (ApplyTT @x5 (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x6))
        (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x7)))))
    :pattern ((FStar.LexicographicOrdering.sym @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid defn_equation_FStar.LexicographicOrdering.sym))
  :named defn_equation_FStar.LexicographicOrdering.sym))
; Equation for FStar.LexicographicOrdering.sym
;;; Fact-ids: Name FStar.LexicographicOrdering.sym; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(123,4-123,7); use=FStar.LexicographicOrdering.fsti(123,4-123,7)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (Valid (FStar.LexicographicOrdering.sym @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
     ;; def=FStar.LexicographicOrdering.fsti(125,2-126,41); use=FStar.LexicographicOrdering.fsti(125,2-126,41)
     (or
      ;; def=FStar.LexicographicOrdering.fsti(125,2-125,41); use=FStar.LexicographicOrdering.fsti(125,2-125,41)
      (and
       ;; def=FStar.LexicographicOrdering.fsti(125,3-125,17); use=FStar.LexicographicOrdering.fsti(125,3-125,17)
       (=
        (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x6)
        (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x7))
       ;; def=FStar.LexicographicOrdering.fsti(125,21-125,40); use=FStar.LexicographicOrdering.fsti(125,21-125,40)
       (Valid
        ;; def=FStar.LexicographicOrdering.fsti(125,21-125,40); use=FStar.LexicographicOrdering.fsti(125,21-125,40)
        (ApplyTT
         (ApplyTT @x4 (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x6))
         (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x7))))
      ;; def=FStar.LexicographicOrdering.fsti(126,2-126,41); use=FStar.LexicographicOrdering.fsti(126,2-126,41)
      (and
       ;; def=FStar.LexicographicOrdering.fsti(126,3-126,17); use=FStar.LexicographicOrdering.fsti(126,3-126,17)
       (=
        (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x6)
        (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x7))
       ;; def=FStar.LexicographicOrdering.fsti(126,21-126,40); use=FStar.LexicographicOrdering.fsti(126,21-126,40)
       (Valid
        ;; def=FStar.LexicographicOrdering.fsti(126,21-126,40); use=FStar.LexicographicOrdering.fsti(126,21-126,40)
        (ApplyTT
         (ApplyTT @x5 (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x6))
         (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x7))))))
    :pattern ((FStar.LexicographicOrdering.sym @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_FStar.LexicographicOrdering.sym))
  :named equation_FStar.LexicographicOrdering.sym))
; free var typing
;;; Fact-ids: Name FStar.LexicographicOrdering.sym; Namespace FStar.LexicographicOrdering
(assert
 (! ;; def=FStar.LexicographicOrdering.fsti(123,4-123,7); use=FStar.LexicographicOrdering.fsti(123,4-123,7)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.WellFounded.binrel @u0 @x2))
      (HasType @x5 (FStar.WellFounded.binrel @u1 @x3))
      (HasType @x6 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
      (HasType @x7 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.LexicographicOrdering.sym @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7) Prims.prop))
    :pattern ((FStar.LexicographicOrdering.sym @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_FStar.LexicographicOrdering.sym))
  :named typing_FStar.LexicographicOrdering.sym))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
; universe local constant
(declare-fun b () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.LexicographicOrdering.lex_t_non_dep @u0 @u1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t_non_dep@tok @u0 @u1) @x2) @x3)
       @x4)
      @x5))
    :pattern ((FStar.LexicographicOrdering.lex_t_non_dep @u0 @u1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_842932160d491aadab5ccbd3da737321))
  :named @kick_partial_app_842932160d491aadab5ccbd3da737321))
; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (r_a: FStar.WellFounded.binrel a)
;   (r_b: FStar.WellFounded.binrel b)
;   (t1: a & b)
;   (t2: a & b)
;   (p: Prims.squash (FStar.LexicographicOrdering.sym r_a r_b t1 t2)).
;   (* - Could not prove post-condition *) FStar.LexicographicOrdering.lex_t_non_dep r_a r_b t1 t2
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sym_sub_lex’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Tm_type b))
       (HasType @x2 (FStar.WellFounded.binrel a @x0))
       (HasType @x3 (FStar.WellFounded.binrel b @x1))
       (HasType @x4 (FStar.Pervasives.Native.tuple2 a b @x0 @x1))
       (HasType @x5 (FStar.Pervasives.Native.tuple2 a b @x0 @x1))
       (HasType @x6 (Prims.squash (FStar.LexicographicOrdering.sym a b @x0 @x1 @x2 @x3 @x4 @x5))))
      ;; def=FStar.LexicographicOrdering.fsti(136,4-136,31); use=FStar.LexicographicOrdering.fsti(137,4-137,6)
      (or
       label_1
       ;; def=FStar.LexicographicOrdering.fsti(136,4-136,31); use=FStar.LexicographicOrdering.fsti(137,4-137,6)
       (Valid
        ;; def=FStar.LexicographicOrdering.fsti(136,4-136,31); use=FStar.LexicographicOrdering.fsti(137,4-137,6)
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.LexicographicOrdering.lex_t_non_dep@tok a b) @x0) @x1)
            @x2)
           @x3)
          @x4)
         @x5))))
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

; QUERY ID: (FStar.LexicographicOrdering.sym_sub_lex, 1)
; STATUS: unsat
