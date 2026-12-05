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
(declare-fun FStar.NormSteps.Delta () Term)
; data constructor proxy: FStar.NormSteps.Delta
(declare-fun FStar.NormSteps.Delta@tok () Term)
; Constructor
(declare-fun FStar.NormSteps.HNF () Term)
; data constructor proxy: FStar.NormSteps.HNF
(declare-fun FStar.NormSteps.HNF@tok () Term)
; Constructor
(declare-fun FStar.NormSteps.Iota () Term)
; data constructor proxy: FStar.NormSteps.Iota
(declare-fun FStar.NormSteps.Iota@tok () Term)
; Constructor
(declare-fun FStar.NormSteps.NBE () Term)
; data constructor proxy: FStar.NormSteps.NBE
(declare-fun FStar.NormSteps.NBE@tok () Term)
; Constructor
(declare-fun FStar.NormSteps.NormDebug () Term)
; data constructor proxy: FStar.NormSteps.NormDebug
(declare-fun FStar.NormSteps.NormDebug@tok () Term)
; Constructor
(declare-fun FStar.NormSteps.Primops () Term)
; data constructor proxy: FStar.NormSteps.Primops
(declare-fun FStar.NormSteps.Primops@tok () Term)
; Constructor
(declare-fun FStar.NormSteps.ReduceProjections () Term)
; data constructor proxy: FStar.NormSteps.ReduceProjections
(declare-fun FStar.NormSteps.ReduceProjections@tok () Term)
; Constructor
(declare-fun FStar.NormSteps.Reify () Term)
; data constructor proxy: FStar.NormSteps.Reify
(declare-fun FStar.NormSteps.Reify@tok () Term)
; Constructor
(declare-fun FStar.NormSteps.Simpl () Term)
; data constructor proxy: FStar.NormSteps.Simpl
(declare-fun FStar.NormSteps.Simpl@tok () Term)
; Constructor
(declare-fun FStar.NormSteps.Unascribe () Term)
; data constructor proxy: FStar.NormSteps.Unascribe
(declare-fun FStar.NormSteps.Unascribe@tok () Term)
; Constructor
(declare-fun FStar.NormSteps.UnfoldAttr (Term) Term)
; Projector
(declare-fun FStar.NormSteps.UnfoldAttr_@_0 (Term) Term)
; Constructor
(declare-fun FStar.NormSteps.UnfoldFully (Term) Term)
; Projector
(declare-fun FStar.NormSteps.UnfoldFully_@_0 (Term) Term)
; Constructor
(declare-fun FStar.NormSteps.UnfoldNamespace (Term) Term)
; Projector
(declare-fun FStar.NormSteps.UnfoldNamespace_@_0 (Term) Term)
; Constructor
(declare-fun FStar.NormSteps.UnfoldOnce (Term) Term)
; Projector
(declare-fun FStar.NormSteps.UnfoldOnce_@_0 (Term) Term)
; Constructor
(declare-fun FStar.NormSteps.UnfoldOnly (Term) Term)
; Projector
(declare-fun FStar.NormSteps.UnfoldOnly_@_0 (Term) Term)
; Constructor
(declare-fun FStar.NormSteps.UnfoldQual (Term) Term)
; Projector
(declare-fun FStar.NormSteps.UnfoldQual_@_0 (Term) Term)
; Constructor
(declare-fun FStar.NormSteps.Unmeta () Term)
; data constructor proxy: FStar.NormSteps.Unmeta
(declare-fun FStar.NormSteps.Unmeta@tok () Term)
; Constructor
(declare-fun FStar.NormSteps.Weak () Term)
; data constructor proxy: FStar.NormSteps.Weak
(declare-fun FStar.NormSteps.Weak@tok () Term)
; Constructor
(declare-fun FStar.NormSteps.Zeta () Term)
; data constructor proxy: FStar.NormSteps.Zeta
(declare-fun FStar.NormSteps.Zeta@tok () Term)
; Constructor
(declare-fun FStar.NormSteps.ZetaFull () Term)
; data constructor proxy: FStar.NormSteps.ZetaFull
(declare-fun FStar.NormSteps.ZetaFull@tok () Term)
; Constructor
(declare-fun FStar.NormSteps.norm_step () Term)
(declare-fun FStar.NormSteps.uu___is_UnfoldOnly (Term) Term)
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
(declare-fun Prims.string () Term)
(declare-fun Tm_refine_48388a5d2b677bc2b5d9056a98b1cd9c () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
; Discriminator definition
(define-fun is-FStar.NormSteps.Delta ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 118) (= __@x0 FStar.NormSteps.Delta)))
; Discriminator definition
(define-fun is-FStar.NormSteps.HNF ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 114) (= __@x0 FStar.NormSteps.HNF)))
; Discriminator definition
(define-fun is-FStar.NormSteps.Iota ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 124) (= __@x0 FStar.NormSteps.Iota)))
; Discriminator definition
(define-fun is-FStar.NormSteps.NBE ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 126) (= __@x0 FStar.NormSteps.NBE)))
; Discriminator definition
(define-fun is-FStar.NormSteps.NormDebug ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 130) (= __@x0 FStar.NormSteps.NormDebug)))
; Discriminator definition
(define-fun is-FStar.NormSteps.Primops ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 116) (= __@x0 FStar.NormSteps.Primops)))
; Discriminator definition
(define-fun is-FStar.NormSteps.ReduceProjections ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 166) (= __@x0 FStar.NormSteps.ReduceProjections)))
; Discriminator definition
(define-fun is-FStar.NormSteps.Reify ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 128) (= __@x0 FStar.NormSteps.Reify)))
; Discriminator definition
(define-fun is-FStar.NormSteps.Simpl ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 110) (= __@x0 FStar.NormSteps.Simpl)))
; Discriminator definition
(define-fun is-FStar.NormSteps.Unascribe ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 164) (= __@x0 FStar.NormSteps.Unascribe)))
; Discriminator definition
(define-fun is-FStar.NormSteps.UnfoldAttr ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 147)
  (= __@x0 (FStar.NormSteps.UnfoldAttr (FStar.NormSteps.UnfoldAttr_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.NormSteps.UnfoldFully ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 142)
  (= __@x0 (FStar.NormSteps.UnfoldFully (FStar.NormSteps.UnfoldFully_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.NormSteps.UnfoldNamespace ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 157)
  (= __@x0 (FStar.NormSteps.UnfoldNamespace (FStar.NormSteps.UnfoldNamespace_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.NormSteps.UnfoldOnce ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 137)
  (= __@x0 (FStar.NormSteps.UnfoldOnce (FStar.NormSteps.UnfoldOnce_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.NormSteps.UnfoldOnly ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 132)
  (= __@x0 (FStar.NormSteps.UnfoldOnly (FStar.NormSteps.UnfoldOnly_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.NormSteps.UnfoldQual ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 152)
  (= __@x0 (FStar.NormSteps.UnfoldQual (FStar.NormSteps.UnfoldQual_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.NormSteps.Unmeta ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 162) (= __@x0 FStar.NormSteps.Unmeta)))
; Discriminator definition
(define-fun is-FStar.NormSteps.Weak ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 112) (= __@x0 FStar.NormSteps.Weak)))
; Discriminator definition
(define-fun is-FStar.NormSteps.Zeta ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 120) (= __@x0 FStar.NormSteps.Zeta)))
; Discriminator definition
(define-fun is-FStar.NormSteps.ZetaFull ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 122) (= __@x0 FStar.NormSteps.ZetaFull)))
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
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= 118 (Term_constr_id FStar.NormSteps.Delta)) :named constructor_distinct_FStar.NormSteps.Delta))
; Constructor distinct
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= 114 (Term_constr_id FStar.NormSteps.HNF)) :named constructor_distinct_FStar.NormSteps.HNF))
; Constructor distinct
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= 124 (Term_constr_id FStar.NormSteps.Iota)) :named constructor_distinct_FStar.NormSteps.Iota))
; Constructor distinct
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= 126 (Term_constr_id FStar.NormSteps.NBE)) :named constructor_distinct_FStar.NormSteps.NBE))
; Constructor distinct
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= 130 (Term_constr_id FStar.NormSteps.NormDebug))
  :named constructor_distinct_FStar.NormSteps.NormDebug))
; Constructor distinct
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= 116 (Term_constr_id FStar.NormSteps.Primops))
  :named constructor_distinct_FStar.NormSteps.Primops))
; Constructor distinct
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= 166 (Term_constr_id FStar.NormSteps.ReduceProjections))
  :named constructor_distinct_FStar.NormSteps.ReduceProjections))
; Constructor distinct
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= 128 (Term_constr_id FStar.NormSteps.Reify)) :named constructor_distinct_FStar.NormSteps.Reify))
; Constructor distinct
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= 110 (Term_constr_id FStar.NormSteps.Simpl)) :named constructor_distinct_FStar.NormSteps.Simpl))
; Constructor distinct
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= 164 (Term_constr_id FStar.NormSteps.Unascribe))
  :named constructor_distinct_FStar.NormSteps.Unascribe))
; Constructor distinct
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(24,4-24,14); use=FStar.NormSteps.fst(24,4-24,14)
  (forall ((@x0 Term))
   (! (= 147 (Term_constr_id (FStar.NormSteps.UnfoldAttr @x0)))
    :pattern ((FStar.NormSteps.UnfoldAttr @x0))
    :qid constructor_distinct_FStar.NormSteps.UnfoldAttr))
  :named constructor_distinct_FStar.NormSteps.UnfoldAttr))
; Constructor distinct
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(23,4-23,15); use=FStar.NormSteps.fst(23,4-23,15)
  (forall ((@x0 Term))
   (! (= 142 (Term_constr_id (FStar.NormSteps.UnfoldFully @x0)))
    :pattern ((FStar.NormSteps.UnfoldFully @x0))
    :qid constructor_distinct_FStar.NormSteps.UnfoldFully))
  :named constructor_distinct_FStar.NormSteps.UnfoldFully))
; Constructor distinct
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(26,4-26,19); use=FStar.NormSteps.fst(26,4-26,19)
  (forall ((@x0 Term))
   (! (= 157 (Term_constr_id (FStar.NormSteps.UnfoldNamespace @x0)))
    :pattern ((FStar.NormSteps.UnfoldNamespace @x0))
    :qid constructor_distinct_FStar.NormSteps.UnfoldNamespace))
  :named constructor_distinct_FStar.NormSteps.UnfoldNamespace))
; Constructor distinct
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(19,4-19,14); use=FStar.NormSteps.fst(19,4-19,14)
  (forall ((@x0 Term))
   (! (= 137 (Term_constr_id (FStar.NormSteps.UnfoldOnce @x0)))
    :pattern ((FStar.NormSteps.UnfoldOnce @x0))
    :qid constructor_distinct_FStar.NormSteps.UnfoldOnce))
  :named constructor_distinct_FStar.NormSteps.UnfoldOnce))
; Constructor distinct
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(18,4-18,14); use=FStar.NormSteps.fst(18,4-18,14)
  (forall ((@x0 Term))
   (! (= 132 (Term_constr_id (FStar.NormSteps.UnfoldOnly @x0)))
    :pattern ((FStar.NormSteps.UnfoldOnly @x0))
    :qid constructor_distinct_FStar.NormSteps.UnfoldOnly))
  :named constructor_distinct_FStar.NormSteps.UnfoldOnly))
; Constructor distinct
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(25,4-25,14); use=FStar.NormSteps.fst(25,4-25,14)
  (forall ((@x0 Term))
   (! (= 152 (Term_constr_id (FStar.NormSteps.UnfoldQual @x0)))
    :pattern ((FStar.NormSteps.UnfoldQual @x0))
    :qid constructor_distinct_FStar.NormSteps.UnfoldQual))
  :named constructor_distinct_FStar.NormSteps.UnfoldQual))
; Constructor distinct
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= 162 (Term_constr_id FStar.NormSteps.Unmeta))
  :named constructor_distinct_FStar.NormSteps.Unmeta))
; Constructor distinct
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= 112 (Term_constr_id FStar.NormSteps.Weak)) :named constructor_distinct_FStar.NormSteps.Weak))
; Constructor distinct
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= 120 (Term_constr_id FStar.NormSteps.Zeta)) :named constructor_distinct_FStar.NormSteps.Zeta))
; Constructor distinct
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= 122 (Term_constr_id FStar.NormSteps.ZetaFull))
  :named constructor_distinct_FStar.NormSteps.ZetaFull))
; Constructor distinct
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= 104 (Term_constr_id FStar.NormSteps.norm_step))
  :named constructor_distinct_FStar.NormSteps.norm_step))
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
; Constructor distinct
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (= 203 (Term_constr_id Prims.string)) :named constructor_distinct_Prims.string))
; data constructor typing elim
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(24,4-24,14); use=FStar.NormSteps.fst(24,4-24,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldAttr @x1) FStar.NormSteps.norm_step)
     (HasTypeFuel @u0 @x1 (Prims.list U_zero Prims.string)))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldAttr @x1) FStar.NormSteps.norm_step))
    :qid data_elim_FStar.NormSteps.UnfoldAttr))
  :named data_elim_FStar.NormSteps.UnfoldAttr))
; data constructor typing elim
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(23,4-23,15); use=FStar.NormSteps.fst(23,4-23,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldFully @x1) FStar.NormSteps.norm_step)
     (HasTypeFuel @u0 @x1 (Prims.list U_zero Prims.string)))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldFully @x1) FStar.NormSteps.norm_step))
    :qid data_elim_FStar.NormSteps.UnfoldFully))
  :named data_elim_FStar.NormSteps.UnfoldFully))
; data constructor typing elim
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(26,4-26,19); use=FStar.NormSteps.fst(26,4-26,19)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldNamespace @x1) FStar.NormSteps.norm_step)
     (HasTypeFuel @u0 @x1 (Prims.list U_zero Prims.string)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldNamespace @x1) FStar.NormSteps.norm_step))
    :qid data_elim_FStar.NormSteps.UnfoldNamespace))
  :named data_elim_FStar.NormSteps.UnfoldNamespace))
; data constructor typing elim
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(19,4-19,14); use=FStar.NormSteps.fst(19,4-19,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldOnce @x1) FStar.NormSteps.norm_step)
     (HasTypeFuel @u0 @x1 (Prims.list U_zero Prims.string)))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldOnce @x1) FStar.NormSteps.norm_step))
    :qid data_elim_FStar.NormSteps.UnfoldOnce))
  :named data_elim_FStar.NormSteps.UnfoldOnce))
; data constructor typing elim
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(18,4-18,14); use=FStar.NormSteps.fst(18,4-18,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldOnly @x1) FStar.NormSteps.norm_step)
     (HasTypeFuel @u0 @x1 (Prims.list U_zero Prims.string)))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldOnly @x1) FStar.NormSteps.norm_step))
    :qid data_elim_FStar.NormSteps.UnfoldOnly))
  :named data_elim_FStar.NormSteps.UnfoldOnly))
; data constructor typing elim
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(25,4-25,14); use=FStar.NormSteps.fst(25,4-25,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldQual @x1) FStar.NormSteps.norm_step)
     (HasTypeFuel @u0 @x1 (Prims.list U_zero Prims.string)))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldQual @x1) FStar.NormSteps.norm_step))
    :qid data_elim_FStar.NormSteps.UnfoldQual))
  :named data_elim_FStar.NormSteps.UnfoldQual))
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
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(11,4-11,9); use=FStar.NormSteps.fst(11,4-11,9)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.NormSteps.Delta FStar.NormSteps.norm_step)
    :pattern ((HasTypeFuel @u0 FStar.NormSteps.Delta FStar.NormSteps.norm_step))
    :qid data_typing_intro_FStar.NormSteps.Delta@tok))
  :named data_typing_intro_FStar.NormSteps.Delta@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(9,4-9,7); use=FStar.NormSteps.fst(9,4-9,7)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.NormSteps.HNF FStar.NormSteps.norm_step)
    :pattern ((HasTypeFuel @u0 FStar.NormSteps.HNF FStar.NormSteps.norm_step))
    :qid data_typing_intro_FStar.NormSteps.HNF@tok))
  :named data_typing_intro_FStar.NormSteps.HNF@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(14,4-14,8); use=FStar.NormSteps.fst(14,4-14,8)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.NormSteps.Iota FStar.NormSteps.norm_step)
    :pattern ((HasTypeFuel @u0 FStar.NormSteps.Iota FStar.NormSteps.norm_step))
    :qid data_typing_intro_FStar.NormSteps.Iota@tok))
  :named data_typing_intro_FStar.NormSteps.Iota@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(15,4-15,7); use=FStar.NormSteps.fst(15,4-15,7)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.NormSteps.NBE FStar.NormSteps.norm_step)
    :pattern ((HasTypeFuel @u0 FStar.NormSteps.NBE FStar.NormSteps.norm_step))
    :qid data_typing_intro_FStar.NormSteps.NBE@tok))
  :named data_typing_intro_FStar.NormSteps.NBE@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(17,4-17,13); use=FStar.NormSteps.fst(17,4-17,13)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.NormSteps.NormDebug FStar.NormSteps.norm_step)
    :pattern ((HasTypeFuel @u0 FStar.NormSteps.NormDebug FStar.NormSteps.norm_step))
    :qid data_typing_intro_FStar.NormSteps.NormDebug@tok))
  :named data_typing_intro_FStar.NormSteps.NormDebug@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(10,4-10,11); use=FStar.NormSteps.fst(10,4-10,11)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.NormSteps.Primops FStar.NormSteps.norm_step)
    :pattern ((HasTypeFuel @u0 FStar.NormSteps.Primops FStar.NormSteps.norm_step))
    :qid data_typing_intro_FStar.NormSteps.Primops@tok))
  :named data_typing_intro_FStar.NormSteps.Primops@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(29,4-29,21); use=FStar.NormSteps.fst(29,4-29,21)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.NormSteps.ReduceProjections FStar.NormSteps.norm_step)
    :pattern ((HasTypeFuel @u0 FStar.NormSteps.ReduceProjections FStar.NormSteps.norm_step))
    :qid data_typing_intro_FStar.NormSteps.ReduceProjections@tok))
  :named data_typing_intro_FStar.NormSteps.ReduceProjections@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(16,4-16,9); use=FStar.NormSteps.fst(16,4-16,9)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.NormSteps.Reify FStar.NormSteps.norm_step)
    :pattern ((HasTypeFuel @u0 FStar.NormSteps.Reify FStar.NormSteps.norm_step))
    :qid data_typing_intro_FStar.NormSteps.Reify@tok))
  :named data_typing_intro_FStar.NormSteps.Reify@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(7,4-7,9); use=FStar.NormSteps.fst(7,4-7,9)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.NormSteps.Simpl FStar.NormSteps.norm_step)
    :pattern ((HasTypeFuel @u0 FStar.NormSteps.Simpl FStar.NormSteps.norm_step))
    :qid data_typing_intro_FStar.NormSteps.Simpl@tok))
  :named data_typing_intro_FStar.NormSteps.Simpl@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(28,4-28,13); use=FStar.NormSteps.fst(28,4-28,13)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.NormSteps.Unascribe FStar.NormSteps.norm_step)
    :pattern ((HasTypeFuel @u0 FStar.NormSteps.Unascribe FStar.NormSteps.norm_step))
    :qid data_typing_intro_FStar.NormSteps.Unascribe@tok))
  :named data_typing_intro_FStar.NormSteps.Unascribe@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(24,4-24,14); use=FStar.NormSteps.fst(24,4-24,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Prims.list U_zero Prims.string))
     (HasTypeFuel @u0 (FStar.NormSteps.UnfoldAttr @x1) FStar.NormSteps.norm_step))
    :pattern ((HasTypeFuel @u0 (FStar.NormSteps.UnfoldAttr @x1) FStar.NormSteps.norm_step))
    :qid data_typing_intro_FStar.NormSteps.UnfoldAttr@tok))
  :named data_typing_intro_FStar.NormSteps.UnfoldAttr@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(23,4-23,15); use=FStar.NormSteps.fst(23,4-23,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Prims.list U_zero Prims.string))
     (HasTypeFuel @u0 (FStar.NormSteps.UnfoldFully @x1) FStar.NormSteps.norm_step))
    :pattern ((HasTypeFuel @u0 (FStar.NormSteps.UnfoldFully @x1) FStar.NormSteps.norm_step))
    :qid data_typing_intro_FStar.NormSteps.UnfoldFully@tok))
  :named data_typing_intro_FStar.NormSteps.UnfoldFully@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(26,4-26,19); use=FStar.NormSteps.fst(26,4-26,19)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Prims.list U_zero Prims.string))
     (HasTypeFuel @u0 (FStar.NormSteps.UnfoldNamespace @x1) FStar.NormSteps.norm_step))
    :pattern ((HasTypeFuel @u0 (FStar.NormSteps.UnfoldNamespace @x1) FStar.NormSteps.norm_step))
    :qid data_typing_intro_FStar.NormSteps.UnfoldNamespace@tok))
  :named data_typing_intro_FStar.NormSteps.UnfoldNamespace@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(19,4-19,14); use=FStar.NormSteps.fst(19,4-19,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Prims.list U_zero Prims.string))
     (HasTypeFuel @u0 (FStar.NormSteps.UnfoldOnce @x1) FStar.NormSteps.norm_step))
    :pattern ((HasTypeFuel @u0 (FStar.NormSteps.UnfoldOnce @x1) FStar.NormSteps.norm_step))
    :qid data_typing_intro_FStar.NormSteps.UnfoldOnce@tok))
  :named data_typing_intro_FStar.NormSteps.UnfoldOnce@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(18,4-18,14); use=FStar.NormSteps.fst(18,4-18,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Prims.list U_zero Prims.string))
     (HasTypeFuel @u0 (FStar.NormSteps.UnfoldOnly @x1) FStar.NormSteps.norm_step))
    :pattern ((HasTypeFuel @u0 (FStar.NormSteps.UnfoldOnly @x1) FStar.NormSteps.norm_step))
    :qid data_typing_intro_FStar.NormSteps.UnfoldOnly@tok))
  :named data_typing_intro_FStar.NormSteps.UnfoldOnly@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(25,4-25,14); use=FStar.NormSteps.fst(25,4-25,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Prims.list U_zero Prims.string))
     (HasTypeFuel @u0 (FStar.NormSteps.UnfoldQual @x1) FStar.NormSteps.norm_step))
    :pattern ((HasTypeFuel @u0 (FStar.NormSteps.UnfoldQual @x1) FStar.NormSteps.norm_step))
    :qid data_typing_intro_FStar.NormSteps.UnfoldQual@tok))
  :named data_typing_intro_FStar.NormSteps.UnfoldQual@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(27,4-27,10); use=FStar.NormSteps.fst(27,4-27,10)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.NormSteps.Unmeta FStar.NormSteps.norm_step)
    :pattern ((HasTypeFuel @u0 FStar.NormSteps.Unmeta FStar.NormSteps.norm_step))
    :qid data_typing_intro_FStar.NormSteps.Unmeta@tok))
  :named data_typing_intro_FStar.NormSteps.Unmeta@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(8,4-8,8); use=FStar.NormSteps.fst(8,4-8,8)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.NormSteps.Weak FStar.NormSteps.norm_step)
    :pattern ((HasTypeFuel @u0 FStar.NormSteps.Weak FStar.NormSteps.norm_step))
    :qid data_typing_intro_FStar.NormSteps.Weak@tok))
  :named data_typing_intro_FStar.NormSteps.Weak@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(12,4-12,8); use=FStar.NormSteps.fst(12,4-12,8)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.NormSteps.Zeta FStar.NormSteps.norm_step)
    :pattern ((HasTypeFuel @u0 FStar.NormSteps.Zeta FStar.NormSteps.norm_step))
    :qid data_typing_intro_FStar.NormSteps.Zeta@tok))
  :named data_typing_intro_FStar.NormSteps.Zeta@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(13,4-13,12); use=FStar.NormSteps.fst(13,4-13,12)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.NormSteps.ZetaFull FStar.NormSteps.norm_step)
    :pattern ((HasTypeFuel @u0 FStar.NormSteps.ZetaFull FStar.NormSteps.norm_step))
    :qid data_typing_intro_FStar.NormSteps.ZetaFull@tok))
  :named data_typing_intro_FStar.NormSteps.ZetaFull@tok))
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
;;; Fact-ids: Name FStar.NormSteps.uu___is_UnfoldOnly; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(18,4-18,14); use=FStar.NormSteps.fst(18,4-18,14)
  (forall ((@x0 Term))
   (! (= (FStar.NormSteps.uu___is_UnfoldOnly @x0) (BoxBool (is-FStar.NormSteps.UnfoldOnly @x0)))
    :pattern ((FStar.NormSteps.uu___is_UnfoldOnly @x0))
    :qid disc_equation_FStar.NormSteps.UnfoldOnly))
  :named disc_equation_FStar.NormSteps.UnfoldOnly))
; equality for proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= FStar.NormSteps.Delta@tok FStar.NormSteps.Delta)
  :named equality_tok_FStar.NormSteps.Delta@tok))
; equality for proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= FStar.NormSteps.HNF@tok FStar.NormSteps.HNF) :named equality_tok_FStar.NormSteps.HNF@tok))
; equality for proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= FStar.NormSteps.Iota@tok FStar.NormSteps.Iota) :named equality_tok_FStar.NormSteps.Iota@tok))
; equality for proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= FStar.NormSteps.NBE@tok FStar.NormSteps.NBE) :named equality_tok_FStar.NormSteps.NBE@tok))
; equality for proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= FStar.NormSteps.NormDebug@tok FStar.NormSteps.NormDebug)
  :named equality_tok_FStar.NormSteps.NormDebug@tok))
; equality for proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= FStar.NormSteps.Primops@tok FStar.NormSteps.Primops)
  :named equality_tok_FStar.NormSteps.Primops@tok))
; equality for proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= FStar.NormSteps.ReduceProjections@tok FStar.NormSteps.ReduceProjections)
  :named equality_tok_FStar.NormSteps.ReduceProjections@tok))
; equality for proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= FStar.NormSteps.Reify@tok FStar.NormSteps.Reify)
  :named equality_tok_FStar.NormSteps.Reify@tok))
; equality for proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= FStar.NormSteps.Simpl@tok FStar.NormSteps.Simpl)
  :named equality_tok_FStar.NormSteps.Simpl@tok))
; equality for proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= FStar.NormSteps.Unascribe@tok FStar.NormSteps.Unascribe)
  :named equality_tok_FStar.NormSteps.Unascribe@tok))
; equality for proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= FStar.NormSteps.Unmeta@tok FStar.NormSteps.Unmeta)
  :named equality_tok_FStar.NormSteps.Unmeta@tok))
; equality for proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= FStar.NormSteps.Weak@tok FStar.NormSteps.Weak) :named equality_tok_FStar.NormSteps.Weak@tok))
; equality for proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= FStar.NormSteps.Zeta@tok FStar.NormSteps.Zeta) :named equality_tok_FStar.NormSteps.Zeta@tok))
; equality for proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (= FStar.NormSteps.ZetaFull@tok FStar.NormSteps.ZetaFull)
  :named equality_tok_FStar.NormSteps.ZetaFull@tok))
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
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(6,5-6,14); use=FStar.NormSteps.fst(6,5-6,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.NormSteps.norm_step)
     (or
      (is-FStar.NormSteps.Simpl @x1)
      (is-FStar.NormSteps.Weak @x1)
      (is-FStar.NormSteps.HNF @x1)
      (is-FStar.NormSteps.Primops @x1)
      (is-FStar.NormSteps.Delta @x1)
      (is-FStar.NormSteps.Zeta @x1)
      (is-FStar.NormSteps.ZetaFull @x1)
      (is-FStar.NormSteps.Iota @x1)
      (is-FStar.NormSteps.NBE @x1)
      (is-FStar.NormSteps.Reify @x1)
      (is-FStar.NormSteps.NormDebug @x1)
      (is-FStar.NormSteps.UnfoldOnly @x1)
      (is-FStar.NormSteps.UnfoldOnce @x1)
      (is-FStar.NormSteps.UnfoldFully @x1)
      (is-FStar.NormSteps.UnfoldAttr @x1)
      (is-FStar.NormSteps.UnfoldQual @x1)
      (is-FStar.NormSteps.UnfoldNamespace @x1)
      (is-FStar.NormSteps.Unmeta @x1)
      (is-FStar.NormSteps.Unascribe @x1)
      (is-FStar.NormSteps.ReduceProjections @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.NormSteps.norm_step))
    :qid fuel_guarded_inversion_FStar.NormSteps.norm_step))
  :named fuel_guarded_inversion_FStar.NormSteps.norm_step))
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
; function token typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named function_token_typing_Prims.string))
; haseq for Tm_refine_48388a5d2b677bc2b5d9056a98b1cd9c
;;; Fact-ids: Name FStar.NormSteps.__proj__UnfoldOnly__item___0; Namespace FStar.NormSteps
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_48388a5d2b677bc2b5d9056a98b1cd9c))
   (Valid (Prims.hasEq U_zero FStar.NormSteps.norm_step)))
  :named haseqTm_refine_48388a5d2b677bc2b5d9056a98b1cd9c))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (HasType FStar.NormSteps.norm_step (Tm_type U_zero))
  :named kinding_FStar.NormSteps.norm_step@tok))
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
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(24,4-24,14); use=FStar.NormSteps.fst(24,4-24,14)
  (forall ((@x0 Term))
   (! (= (FStar.NormSteps.UnfoldAttr_@_0 (FStar.NormSteps.UnfoldAttr @x0)) @x0)
    :pattern ((FStar.NormSteps.UnfoldAttr @x0))
    :qid projection_inverse_FStar.NormSteps.UnfoldAttr_@_0))
  :named projection_inverse_FStar.NormSteps.UnfoldAttr_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(23,4-23,15); use=FStar.NormSteps.fst(23,4-23,15)
  (forall ((@x0 Term))
   (! (= (FStar.NormSteps.UnfoldFully_@_0 (FStar.NormSteps.UnfoldFully @x0)) @x0)
    :pattern ((FStar.NormSteps.UnfoldFully @x0))
    :qid projection_inverse_FStar.NormSteps.UnfoldFully_@_0))
  :named projection_inverse_FStar.NormSteps.UnfoldFully_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(26,4-26,19); use=FStar.NormSteps.fst(26,4-26,19)
  (forall ((@x0 Term))
   (! (= (FStar.NormSteps.UnfoldNamespace_@_0 (FStar.NormSteps.UnfoldNamespace @x0)) @x0)
    :pattern ((FStar.NormSteps.UnfoldNamespace @x0))
    :qid projection_inverse_FStar.NormSteps.UnfoldNamespace_@_0))
  :named projection_inverse_FStar.NormSteps.UnfoldNamespace_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(19,4-19,14); use=FStar.NormSteps.fst(19,4-19,14)
  (forall ((@x0 Term))
   (! (= (FStar.NormSteps.UnfoldOnce_@_0 (FStar.NormSteps.UnfoldOnce @x0)) @x0)
    :pattern ((FStar.NormSteps.UnfoldOnce @x0))
    :qid projection_inverse_FStar.NormSteps.UnfoldOnce_@_0))
  :named projection_inverse_FStar.NormSteps.UnfoldOnce_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(18,4-18,14); use=FStar.NormSteps.fst(18,4-18,14)
  (forall ((@x0 Term))
   (! (= (FStar.NormSteps.UnfoldOnly_@_0 (FStar.NormSteps.UnfoldOnly @x0)) @x0)
    :pattern ((FStar.NormSteps.UnfoldOnly @x0))
    :qid projection_inverse_FStar.NormSteps.UnfoldOnly_@_0))
  :named projection_inverse_FStar.NormSteps.UnfoldOnly_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(25,4-25,14); use=FStar.NormSteps.fst(25,4-25,14)
  (forall ((@x0 Term))
   (! (= (FStar.NormSteps.UnfoldQual_@_0 (FStar.NormSteps.UnfoldQual @x0)) @x0)
    :pattern ((FStar.NormSteps.UnfoldQual @x0))
    :qid projection_inverse_FStar.NormSteps.UnfoldQual_@_0))
  :named projection_inverse_FStar.NormSteps.UnfoldQual_@_0))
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
;;; Fact-ids: Name FStar.NormSteps.__proj__UnfoldOnly__item___0; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(18,4-18,14); use=FStar.NormSteps.fst(18,4-18,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_48388a5d2b677bc2b5d9056a98b1cd9c)
     (and
      (HasTypeFuel @u0 @x1 FStar.NormSteps.norm_step)
      ;; def=FStar.NormSteps.fst(18,4-18,14); use=FStar.NormSteps.fst(18,4-18,14)
      (BoxBool_proj_0 (FStar.NormSteps.uu___is_UnfoldOnly @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_48388a5d2b677bc2b5d9056a98b1cd9c))
    :qid refinement_interpretation_Tm_refine_48388a5d2b677bc2b5d9056a98b1cd9c))
  :named refinement_interpretation_Tm_refine_48388a5d2b677bc2b5d9056a98b1cd9c))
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
;;; Fact-ids: Name FStar.NormSteps.__proj__UnfoldOnly__item___0; Namespace FStar.NormSteps
(assert
 (! (HasType Tm_refine_48388a5d2b677bc2b5d9056a98b1cd9c (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_48388a5d2b677bc2b5d9056a98b1cd9c))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; string inversion
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Prims.string) (is-BoxString @x1))
    :pattern ((HasTypeFuel @u0 @x1 Prims.string))
    :qid string_inversion))
  :named string_inversion))
; string typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (forall ((@u0 FString))
   (! (HasType (BoxString @u0) Prims.string) :pattern ((BoxString @u0)) :qid string_typing))
  :named string_typing))
; subterm ordering
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(24,4-24,14); use=FStar.NormSteps.fst(24,4-24,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldAttr @x1) FStar.NormSteps.norm_step)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.NormSteps.UnfoldAttr @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldAttr @x1) FStar.NormSteps.norm_step))
    :qid subterm_ordering_FStar.NormSteps.UnfoldAttr))
  :named subterm_ordering_FStar.NormSteps.UnfoldAttr))
; subterm ordering
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(23,4-23,15); use=FStar.NormSteps.fst(23,4-23,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldFully @x1) FStar.NormSteps.norm_step)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.NormSteps.UnfoldFully @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldFully @x1) FStar.NormSteps.norm_step))
    :qid subterm_ordering_FStar.NormSteps.UnfoldFully))
  :named subterm_ordering_FStar.NormSteps.UnfoldFully))
; subterm ordering
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(26,4-26,19); use=FStar.NormSteps.fst(26,4-26,19)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldNamespace @x1) FStar.NormSteps.norm_step)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.NormSteps.UnfoldNamespace @x1))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldNamespace @x1) FStar.NormSteps.norm_step))
    :qid subterm_ordering_FStar.NormSteps.UnfoldNamespace))
  :named subterm_ordering_FStar.NormSteps.UnfoldNamespace))
; subterm ordering
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(19,4-19,14); use=FStar.NormSteps.fst(19,4-19,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldOnce @x1) FStar.NormSteps.norm_step)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.NormSteps.UnfoldOnce @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldOnce @x1) FStar.NormSteps.norm_step))
    :qid subterm_ordering_FStar.NormSteps.UnfoldOnce))
  :named subterm_ordering_FStar.NormSteps.UnfoldOnce))
; subterm ordering
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(18,4-18,14); use=FStar.NormSteps.fst(18,4-18,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldOnly @x1) FStar.NormSteps.norm_step)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.NormSteps.UnfoldOnly @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldOnly @x1) FStar.NormSteps.norm_step))
    :qid subterm_ordering_FStar.NormSteps.UnfoldOnly))
  :named subterm_ordering_FStar.NormSteps.UnfoldOnly))
; subterm ordering
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(25,4-25,14); use=FStar.NormSteps.fst(25,4-25,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldQual @x1) FStar.NormSteps.norm_step)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.NormSteps.UnfoldQual @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.NormSteps.UnfoldQual @x1) FStar.NormSteps.norm_step))
    :qid subterm_ordering_FStar.NormSteps.UnfoldQual))
  :named subterm_ordering_FStar.NormSteps.UnfoldQual))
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
;;; Fact-ids: Name FStar.NormSteps.uu___is_UnfoldOnly; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(18,4-18,14); use=FStar.NormSteps.fst(18,4-18,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.NormSteps.norm_step)
     (HasType (FStar.NormSteps.uu___is_UnfoldOnly @x0) Prims.bool))
    :pattern ((FStar.NormSteps.uu___is_UnfoldOnly @x0))
    :qid typing_FStar.NormSteps.uu___is_UnfoldOnly))
  :named typing_FStar.NormSteps.uu___is_UnfoldOnly))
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
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named typing_Prims.string))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (HasType FStar.NormSteps.Delta@tok FStar.NormSteps.norm_step)
  :named typing_tok_FStar.NormSteps.Delta@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (HasType FStar.NormSteps.HNF@tok FStar.NormSteps.norm_step)
  :named typing_tok_FStar.NormSteps.HNF@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (HasType FStar.NormSteps.Iota@tok FStar.NormSteps.norm_step)
  :named typing_tok_FStar.NormSteps.Iota@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (HasType FStar.NormSteps.NBE@tok FStar.NormSteps.norm_step)
  :named typing_tok_FStar.NormSteps.NBE@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (HasType FStar.NormSteps.NormDebug@tok FStar.NormSteps.norm_step)
  :named typing_tok_FStar.NormSteps.NormDebug@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (HasType FStar.NormSteps.Primops@tok FStar.NormSteps.norm_step)
  :named typing_tok_FStar.NormSteps.Primops@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (HasType FStar.NormSteps.ReduceProjections@tok FStar.NormSteps.norm_step)
  :named typing_tok_FStar.NormSteps.ReduceProjections@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (HasType FStar.NormSteps.Reify@tok FStar.NormSteps.norm_step)
  :named typing_tok_FStar.NormSteps.Reify@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (HasType FStar.NormSteps.Simpl@tok FStar.NormSteps.norm_step)
  :named typing_tok_FStar.NormSteps.Simpl@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (HasType FStar.NormSteps.Unascribe@tok FStar.NormSteps.norm_step)
  :named typing_tok_FStar.NormSteps.Unascribe@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (HasType FStar.NormSteps.Unmeta@tok FStar.NormSteps.norm_step)
  :named typing_tok_FStar.NormSteps.Unmeta@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (HasType FStar.NormSteps.Weak@tok FStar.NormSteps.norm_step)
  :named typing_tok_FStar.NormSteps.Weak@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (HasType FStar.NormSteps.Zeta@tok FStar.NormSteps.norm_step)
  :named typing_tok_FStar.NormSteps.Zeta@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.NormSteps.norm_step; Namespace FStar.NormSteps; Name FStar.NormSteps.Simpl; Namespace FStar.NormSteps; Name FStar.NormSteps.Weak; Namespace FStar.NormSteps; Name FStar.NormSteps.HNF; Namespace FStar.NormSteps; Name FStar.NormSteps.Primops; Namespace FStar.NormSteps; Name FStar.NormSteps.Delta; Namespace FStar.NormSteps; Name FStar.NormSteps.Zeta; Namespace FStar.NormSteps; Name FStar.NormSteps.ZetaFull; Namespace FStar.NormSteps; Name FStar.NormSteps.Iota; Namespace FStar.NormSteps; Name FStar.NormSteps.NBE; Namespace FStar.NormSteps; Name FStar.NormSteps.Reify; Namespace FStar.NormSteps; Name FStar.NormSteps.NormDebug; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnly; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldOnce; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldFully; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldAttr; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldQual; Namespace FStar.NormSteps; Name FStar.NormSteps.UnfoldNamespace; Namespace FStar.NormSteps; Name FStar.NormSteps.Unmeta; Namespace FStar.NormSteps; Name FStar.NormSteps.Unascribe; Namespace FStar.NormSteps; Name FStar.NormSteps.ReduceProjections; Namespace FStar.NormSteps
(assert
 (! (HasType FStar.NormSteps.ZetaFull@tok FStar.NormSteps.norm_step)
  :named typing_tok_FStar.NormSteps.ZetaFull@tok))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.NormSteps.norm_step{UnfoldOnly? _}).
;   (* - Could not prove post-condition *) ~(UnfoldOnly? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__UnfoldOnly__item___0’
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
       (HasType @x0 Tm_refine_48388a5d2b677bc2b5d9056a98b1cd9c)
       ;; def=FStar.NormSteps.fst(18,4-18,14); use=FStar.NormSteps.fst(18,4-18,14)
       (not
        ;; def=FStar.NormSteps.fst(18,4-18,14); use=FStar.NormSteps.fst(18,4-18,14)
        (BoxBool_proj_0 (FStar.NormSteps.uu___is_UnfoldOnly @x0))))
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

; QUERY ID: (FStar.NormSteps.__proj__UnfoldOnly__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.NormSteps.uu___is_UnfoldOnce (Term) Term)
(declare-fun Tm_refine_e553b4137d0b142a6a9e219e8528844f () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.NormSteps.uu___is_UnfoldOnce; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(19,4-19,14); use=FStar.NormSteps.fst(19,4-19,14)
  (forall ((@x0 Term))
   (! (= (FStar.NormSteps.uu___is_UnfoldOnce @x0) (BoxBool (is-FStar.NormSteps.UnfoldOnce @x0)))
    :pattern ((FStar.NormSteps.uu___is_UnfoldOnce @x0))
    :qid disc_equation_FStar.NormSteps.UnfoldOnce))
  :named disc_equation_FStar.NormSteps.UnfoldOnce))
; haseq for Tm_refine_e553b4137d0b142a6a9e219e8528844f
;;; Fact-ids: Name FStar.NormSteps.__proj__UnfoldOnce__item___0; Namespace FStar.NormSteps
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_e553b4137d0b142a6a9e219e8528844f))
   (Valid (Prims.hasEq U_zero FStar.NormSteps.norm_step)))
  :named haseqTm_refine_e553b4137d0b142a6a9e219e8528844f))
; refinement_interpretation
;;; Fact-ids: Name FStar.NormSteps.__proj__UnfoldOnce__item___0; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(19,4-19,14); use=FStar.NormSteps.fst(19,4-19,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_e553b4137d0b142a6a9e219e8528844f)
     (and
      (HasTypeFuel @u0 @x1 FStar.NormSteps.norm_step)
      ;; def=FStar.NormSteps.fst(19,4-19,14); use=FStar.NormSteps.fst(19,4-19,14)
      (BoxBool_proj_0 (FStar.NormSteps.uu___is_UnfoldOnce @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_e553b4137d0b142a6a9e219e8528844f))
    :qid refinement_interpretation_Tm_refine_e553b4137d0b142a6a9e219e8528844f))
  :named refinement_interpretation_Tm_refine_e553b4137d0b142a6a9e219e8528844f))
; refinement kinding
;;; Fact-ids: Name FStar.NormSteps.__proj__UnfoldOnce__item___0; Namespace FStar.NormSteps
(assert
 (! (HasType Tm_refine_e553b4137d0b142a6a9e219e8528844f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_e553b4137d0b142a6a9e219e8528844f))
; free var typing
;;; Fact-ids: Name FStar.NormSteps.uu___is_UnfoldOnce; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(19,4-19,14); use=FStar.NormSteps.fst(19,4-19,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.NormSteps.norm_step)
     (HasType (FStar.NormSteps.uu___is_UnfoldOnce @x0) Prims.bool))
    :pattern ((FStar.NormSteps.uu___is_UnfoldOnce @x0))
    :qid typing_FStar.NormSteps.uu___is_UnfoldOnce))
  :named typing_FStar.NormSteps.uu___is_UnfoldOnce))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.NormSteps.norm_step{UnfoldOnce? _}).
;   (* - Could not prove post-condition *) ~(UnfoldOnce? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__UnfoldOnce__item___0’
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
       (HasType @x0 Tm_refine_e553b4137d0b142a6a9e219e8528844f)
       ;; def=FStar.NormSteps.fst(19,4-19,14); use=FStar.NormSteps.fst(19,4-19,14)
       (not
        ;; def=FStar.NormSteps.fst(19,4-19,14); use=FStar.NormSteps.fst(19,4-19,14)
        (BoxBool_proj_0 (FStar.NormSteps.uu___is_UnfoldOnce @x0))))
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

; QUERY ID: (FStar.NormSteps.__proj__UnfoldOnce__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.NormSteps.uu___is_UnfoldFully (Term) Term)
(declare-fun Tm_refine_a8dc79c2e39574e6fd4ce5b5dffbd447 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.NormSteps.uu___is_UnfoldFully; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(23,4-23,15); use=FStar.NormSteps.fst(23,4-23,15)
  (forall ((@x0 Term))
   (! (= (FStar.NormSteps.uu___is_UnfoldFully @x0) (BoxBool (is-FStar.NormSteps.UnfoldFully @x0)))
    :pattern ((FStar.NormSteps.uu___is_UnfoldFully @x0))
    :qid disc_equation_FStar.NormSteps.UnfoldFully))
  :named disc_equation_FStar.NormSteps.UnfoldFully))
; haseq for Tm_refine_a8dc79c2e39574e6fd4ce5b5dffbd447
;;; Fact-ids: Name FStar.NormSteps.__proj__UnfoldFully__item___0; Namespace FStar.NormSteps
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_a8dc79c2e39574e6fd4ce5b5dffbd447))
   (Valid (Prims.hasEq U_zero FStar.NormSteps.norm_step)))
  :named haseqTm_refine_a8dc79c2e39574e6fd4ce5b5dffbd447))
; refinement_interpretation
;;; Fact-ids: Name FStar.NormSteps.__proj__UnfoldFully__item___0; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(23,4-23,15); use=FStar.NormSteps.fst(23,4-23,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_a8dc79c2e39574e6fd4ce5b5dffbd447)
     (and
      (HasTypeFuel @u0 @x1 FStar.NormSteps.norm_step)
      ;; def=FStar.NormSteps.fst(23,4-23,15); use=FStar.NormSteps.fst(23,4-23,15)
      (BoxBool_proj_0 (FStar.NormSteps.uu___is_UnfoldFully @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_a8dc79c2e39574e6fd4ce5b5dffbd447))
    :qid refinement_interpretation_Tm_refine_a8dc79c2e39574e6fd4ce5b5dffbd447))
  :named refinement_interpretation_Tm_refine_a8dc79c2e39574e6fd4ce5b5dffbd447))
; refinement kinding
;;; Fact-ids: Name FStar.NormSteps.__proj__UnfoldFully__item___0; Namespace FStar.NormSteps
(assert
 (! (HasType Tm_refine_a8dc79c2e39574e6fd4ce5b5dffbd447 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_a8dc79c2e39574e6fd4ce5b5dffbd447))
; free var typing
;;; Fact-ids: Name FStar.NormSteps.uu___is_UnfoldFully; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(23,4-23,15); use=FStar.NormSteps.fst(23,4-23,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.NormSteps.norm_step)
     (HasType (FStar.NormSteps.uu___is_UnfoldFully @x0) Prims.bool))
    :pattern ((FStar.NormSteps.uu___is_UnfoldFully @x0))
    :qid typing_FStar.NormSteps.uu___is_UnfoldFully))
  :named typing_FStar.NormSteps.uu___is_UnfoldFully))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.NormSteps.norm_step{UnfoldFully? _}).
;   (* - Could not prove post-condition *) ~(UnfoldFully? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__UnfoldFully__item___0’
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
       (HasType @x0 Tm_refine_a8dc79c2e39574e6fd4ce5b5dffbd447)
       ;; def=FStar.NormSteps.fst(23,4-23,15); use=FStar.NormSteps.fst(23,4-23,15)
       (not
        ;; def=FStar.NormSteps.fst(23,4-23,15); use=FStar.NormSteps.fst(23,4-23,15)
        (BoxBool_proj_0 (FStar.NormSteps.uu___is_UnfoldFully @x0))))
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

; QUERY ID: (FStar.NormSteps.__proj__UnfoldFully__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.NormSteps.uu___is_UnfoldAttr (Term) Term)
(declare-fun Tm_refine_4bdae4b869df82dcddbbef5cc06525f8 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.NormSteps.uu___is_UnfoldAttr; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(24,4-24,14); use=FStar.NormSteps.fst(24,4-24,14)
  (forall ((@x0 Term))
   (! (= (FStar.NormSteps.uu___is_UnfoldAttr @x0) (BoxBool (is-FStar.NormSteps.UnfoldAttr @x0)))
    :pattern ((FStar.NormSteps.uu___is_UnfoldAttr @x0))
    :qid disc_equation_FStar.NormSteps.UnfoldAttr))
  :named disc_equation_FStar.NormSteps.UnfoldAttr))
; haseq for Tm_refine_4bdae4b869df82dcddbbef5cc06525f8
;;; Fact-ids: Name FStar.NormSteps.__proj__UnfoldAttr__item___0; Namespace FStar.NormSteps
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4bdae4b869df82dcddbbef5cc06525f8))
   (Valid (Prims.hasEq U_zero FStar.NormSteps.norm_step)))
  :named haseqTm_refine_4bdae4b869df82dcddbbef5cc06525f8))
; refinement_interpretation
;;; Fact-ids: Name FStar.NormSteps.__proj__UnfoldAttr__item___0; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(24,4-24,14); use=FStar.NormSteps.fst(24,4-24,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4bdae4b869df82dcddbbef5cc06525f8)
     (and
      (HasTypeFuel @u0 @x1 FStar.NormSteps.norm_step)
      ;; def=FStar.NormSteps.fst(24,4-24,14); use=FStar.NormSteps.fst(24,4-24,14)
      (BoxBool_proj_0 (FStar.NormSteps.uu___is_UnfoldAttr @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4bdae4b869df82dcddbbef5cc06525f8))
    :qid refinement_interpretation_Tm_refine_4bdae4b869df82dcddbbef5cc06525f8))
  :named refinement_interpretation_Tm_refine_4bdae4b869df82dcddbbef5cc06525f8))
; refinement kinding
;;; Fact-ids: Name FStar.NormSteps.__proj__UnfoldAttr__item___0; Namespace FStar.NormSteps
(assert
 (! (HasType Tm_refine_4bdae4b869df82dcddbbef5cc06525f8 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4bdae4b869df82dcddbbef5cc06525f8))
; free var typing
;;; Fact-ids: Name FStar.NormSteps.uu___is_UnfoldAttr; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(24,4-24,14); use=FStar.NormSteps.fst(24,4-24,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.NormSteps.norm_step)
     (HasType (FStar.NormSteps.uu___is_UnfoldAttr @x0) Prims.bool))
    :pattern ((FStar.NormSteps.uu___is_UnfoldAttr @x0))
    :qid typing_FStar.NormSteps.uu___is_UnfoldAttr))
  :named typing_FStar.NormSteps.uu___is_UnfoldAttr))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.NormSteps.norm_step{UnfoldAttr? _}).
;   (* - Could not prove post-condition *) ~(UnfoldAttr? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__UnfoldAttr__item___0’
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
       (HasType @x0 Tm_refine_4bdae4b869df82dcddbbef5cc06525f8)
       ;; def=FStar.NormSteps.fst(24,4-24,14); use=FStar.NormSteps.fst(24,4-24,14)
       (not
        ;; def=FStar.NormSteps.fst(24,4-24,14); use=FStar.NormSteps.fst(24,4-24,14)
        (BoxBool_proj_0 (FStar.NormSteps.uu___is_UnfoldAttr @x0))))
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

; QUERY ID: (FStar.NormSteps.__proj__UnfoldAttr__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.NormSteps.uu___is_UnfoldQual (Term) Term)
(declare-fun Tm_refine_b7e6535de882abfc127cc30fc69f2a67 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.NormSteps.uu___is_UnfoldQual; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(25,4-25,14); use=FStar.NormSteps.fst(25,4-25,14)
  (forall ((@x0 Term))
   (! (= (FStar.NormSteps.uu___is_UnfoldQual @x0) (BoxBool (is-FStar.NormSteps.UnfoldQual @x0)))
    :pattern ((FStar.NormSteps.uu___is_UnfoldQual @x0))
    :qid disc_equation_FStar.NormSteps.UnfoldQual))
  :named disc_equation_FStar.NormSteps.UnfoldQual))
; haseq for Tm_refine_b7e6535de882abfc127cc30fc69f2a67
;;; Fact-ids: Name FStar.NormSteps.__proj__UnfoldQual__item___0; Namespace FStar.NormSteps
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_b7e6535de882abfc127cc30fc69f2a67))
   (Valid (Prims.hasEq U_zero FStar.NormSteps.norm_step)))
  :named haseqTm_refine_b7e6535de882abfc127cc30fc69f2a67))
; refinement_interpretation
;;; Fact-ids: Name FStar.NormSteps.__proj__UnfoldQual__item___0; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(25,4-25,14); use=FStar.NormSteps.fst(25,4-25,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b7e6535de882abfc127cc30fc69f2a67)
     (and
      (HasTypeFuel @u0 @x1 FStar.NormSteps.norm_step)
      ;; def=FStar.NormSteps.fst(25,4-25,14); use=FStar.NormSteps.fst(25,4-25,14)
      (BoxBool_proj_0 (FStar.NormSteps.uu___is_UnfoldQual @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_b7e6535de882abfc127cc30fc69f2a67))
    :qid refinement_interpretation_Tm_refine_b7e6535de882abfc127cc30fc69f2a67))
  :named refinement_interpretation_Tm_refine_b7e6535de882abfc127cc30fc69f2a67))
; refinement kinding
;;; Fact-ids: Name FStar.NormSteps.__proj__UnfoldQual__item___0; Namespace FStar.NormSteps
(assert
 (! (HasType Tm_refine_b7e6535de882abfc127cc30fc69f2a67 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b7e6535de882abfc127cc30fc69f2a67))
; free var typing
;;; Fact-ids: Name FStar.NormSteps.uu___is_UnfoldQual; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(25,4-25,14); use=FStar.NormSteps.fst(25,4-25,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.NormSteps.norm_step)
     (HasType (FStar.NormSteps.uu___is_UnfoldQual @x0) Prims.bool))
    :pattern ((FStar.NormSteps.uu___is_UnfoldQual @x0))
    :qid typing_FStar.NormSteps.uu___is_UnfoldQual))
  :named typing_FStar.NormSteps.uu___is_UnfoldQual))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.NormSteps.norm_step{UnfoldQual? _}).
;   (* - Could not prove post-condition *) ~(UnfoldQual? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__UnfoldQual__item___0’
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
       (HasType @x0 Tm_refine_b7e6535de882abfc127cc30fc69f2a67)
       ;; def=FStar.NormSteps.fst(25,4-25,14); use=FStar.NormSteps.fst(25,4-25,14)
       (not
        ;; def=FStar.NormSteps.fst(25,4-25,14); use=FStar.NormSteps.fst(25,4-25,14)
        (BoxBool_proj_0 (FStar.NormSteps.uu___is_UnfoldQual @x0))))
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

; QUERY ID: (FStar.NormSteps.__proj__UnfoldQual__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.NormSteps.uu___is_UnfoldNamespace (Term) Term)
(declare-fun Tm_refine_693c62f6e606699dcca880ea43c4a93e () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.NormSteps.uu___is_UnfoldNamespace; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(26,4-26,19); use=FStar.NormSteps.fst(26,4-26,19)
  (forall ((@x0 Term))
   (! (=
     (FStar.NormSteps.uu___is_UnfoldNamespace @x0)
     (BoxBool (is-FStar.NormSteps.UnfoldNamespace @x0)))
    :pattern ((FStar.NormSteps.uu___is_UnfoldNamespace @x0))
    :qid disc_equation_FStar.NormSteps.UnfoldNamespace))
  :named disc_equation_FStar.NormSteps.UnfoldNamespace))
; haseq for Tm_refine_693c62f6e606699dcca880ea43c4a93e
;;; Fact-ids: Name FStar.NormSteps.__proj__UnfoldNamespace__item___0; Namespace FStar.NormSteps
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_693c62f6e606699dcca880ea43c4a93e))
   (Valid (Prims.hasEq U_zero FStar.NormSteps.norm_step)))
  :named haseqTm_refine_693c62f6e606699dcca880ea43c4a93e))
; refinement_interpretation
;;; Fact-ids: Name FStar.NormSteps.__proj__UnfoldNamespace__item___0; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(26,4-26,19); use=FStar.NormSteps.fst(26,4-26,19)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_693c62f6e606699dcca880ea43c4a93e)
     (and
      (HasTypeFuel @u0 @x1 FStar.NormSteps.norm_step)
      ;; def=FStar.NormSteps.fst(26,4-26,19); use=FStar.NormSteps.fst(26,4-26,19)
      (BoxBool_proj_0 (FStar.NormSteps.uu___is_UnfoldNamespace @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_693c62f6e606699dcca880ea43c4a93e))
    :qid refinement_interpretation_Tm_refine_693c62f6e606699dcca880ea43c4a93e))
  :named refinement_interpretation_Tm_refine_693c62f6e606699dcca880ea43c4a93e))
; refinement kinding
;;; Fact-ids: Name FStar.NormSteps.__proj__UnfoldNamespace__item___0; Namespace FStar.NormSteps
(assert
 (! (HasType Tm_refine_693c62f6e606699dcca880ea43c4a93e (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_693c62f6e606699dcca880ea43c4a93e))
; free var typing
;;; Fact-ids: Name FStar.NormSteps.uu___is_UnfoldNamespace; Namespace FStar.NormSteps
(assert
 (! ;; def=FStar.NormSteps.fst(26,4-26,19); use=FStar.NormSteps.fst(26,4-26,19)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.NormSteps.norm_step)
     (HasType (FStar.NormSteps.uu___is_UnfoldNamespace @x0) Prims.bool))
    :pattern ((FStar.NormSteps.uu___is_UnfoldNamespace @x0))
    :qid typing_FStar.NormSteps.uu___is_UnfoldNamespace))
  :named typing_FStar.NormSteps.uu___is_UnfoldNamespace))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.NormSteps.norm_step{UnfoldNamespace? _}).
;   (* - Could not prove post-condition *) ~(UnfoldNamespace? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__UnfoldNamespace__item___0’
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
       (HasType @x0 Tm_refine_693c62f6e606699dcca880ea43c4a93e)
       ;; def=FStar.NormSteps.fst(26,4-26,19); use=FStar.NormSteps.fst(26,4-26,19)
       (not
        ;; def=FStar.NormSteps.fst(26,4-26,19); use=FStar.NormSteps.fst(26,4-26,19)
        (BoxBool_proj_0 (FStar.NormSteps.uu___is_UnfoldNamespace @x0))))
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

; QUERY ID: (FStar.NormSteps.__proj__UnfoldNamespace__item___0, 1)
; STATUS: unsat
