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
(declare-fun FStar.Integers.W128 () Term)
; data constructor proxy: FStar.Integers.W128
(declare-fun FStar.Integers.W128@tok () Term)
; Constructor
(declare-fun FStar.Integers.W16 () Term)
; data constructor proxy: FStar.Integers.W16
(declare-fun FStar.Integers.W16@tok () Term)
; Constructor
(declare-fun FStar.Integers.W32 () Term)
; data constructor proxy: FStar.Integers.W32
(declare-fun FStar.Integers.W32@tok () Term)
; Constructor
(declare-fun FStar.Integers.W64 () Term)
; data constructor proxy: FStar.Integers.W64
(declare-fun FStar.Integers.W64@tok () Term)
; Constructor
(declare-fun FStar.Integers.W8 () Term)
; data constructor proxy: FStar.Integers.W8
(declare-fun FStar.Integers.W8@tok () Term)
; Constructor
(declare-fun FStar.Integers.Winfinite () Term)
; data constructor proxy: FStar.Integers.Winfinite
(declare-fun FStar.Integers.Winfinite@tok () Term)
(declare-fun FStar.Integers.uu___is_W128 (Term) Term)
(declare-fun FStar.Integers.uu___is_W16 (Term) Term)
(declare-fun FStar.Integers.uu___is_W32 (Term) Term)
(declare-fun FStar.Integers.uu___is_W64 (Term) Term)
(declare-fun FStar.Integers.uu___is_W8 (Term) Term)
(declare-fun FStar.Integers.uu___is_Winfinite (Term) Term)
; Constructor
(declare-fun FStar.Integers.width () Term)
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
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Integers.W128 ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 154) (= __@x0 FStar.Integers.W128)))
; Discriminator definition
(define-fun is-FStar.Integers.W16 ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 148) (= __@x0 FStar.Integers.W16)))
; Discriminator definition
(define-fun is-FStar.Integers.W32 ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 150) (= __@x0 FStar.Integers.W32)))
; Discriminator definition
(define-fun is-FStar.Integers.W64 ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 152) (= __@x0 FStar.Integers.W64)))
; Discriminator definition
(define-fun is-FStar.Integers.W8 ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 146) (= __@x0 FStar.Integers.W8)))
; Discriminator definition
(define-fun is-FStar.Integers.Winfinite ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 156) (= __@x0 FStar.Integers.Winfinite)))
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
; Assumption: FStar.Integers.width__uu___haseq
;;; Fact-ids: Name FStar.Integers.width__uu___haseq; Namespace FStar.Integers
(assert
 (! (Valid (Prims.hasEq U_zero FStar.Integers.width))
  :named assumption_FStar.Integers.width__uu___haseq))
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
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= 154 (Term_constr_id FStar.Integers.W128)) :named constructor_distinct_FStar.Integers.W128))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= 148 (Term_constr_id FStar.Integers.W16)) :named constructor_distinct_FStar.Integers.W16))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= 150 (Term_constr_id FStar.Integers.W32)) :named constructor_distinct_FStar.Integers.W32))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= 152 (Term_constr_id FStar.Integers.W64)) :named constructor_distinct_FStar.Integers.W64))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= 146 (Term_constr_id FStar.Integers.W8)) :named constructor_distinct_FStar.Integers.W8))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= 156 (Term_constr_id FStar.Integers.Winfinite))
  :named constructor_distinct_FStar.Integers.Winfinite))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= 140 (Term_constr_id FStar.Integers.width)) :named constructor_distinct_FStar.Integers.width))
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
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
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
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(31,4-31,8); use=FStar.Integers.fst(31,4-31,8)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Integers.W128 FStar.Integers.width)
    :pattern ((HasTypeFuel @u0 FStar.Integers.W128 FStar.Integers.width))
    :qid data_typing_intro_FStar.Integers.W128@tok))
  :named data_typing_intro_FStar.Integers.W128@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(28,4-28,7); use=FStar.Integers.fst(28,4-28,7)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Integers.W16 FStar.Integers.width)
    :pattern ((HasTypeFuel @u0 FStar.Integers.W16 FStar.Integers.width))
    :qid data_typing_intro_FStar.Integers.W16@tok))
  :named data_typing_intro_FStar.Integers.W16@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(29,4-29,7); use=FStar.Integers.fst(29,4-29,7)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Integers.W32 FStar.Integers.width)
    :pattern ((HasTypeFuel @u0 FStar.Integers.W32 FStar.Integers.width))
    :qid data_typing_intro_FStar.Integers.W32@tok))
  :named data_typing_intro_FStar.Integers.W32@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(30,4-30,7); use=FStar.Integers.fst(30,4-30,7)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Integers.W64 FStar.Integers.width)
    :pattern ((HasTypeFuel @u0 FStar.Integers.W64 FStar.Integers.width))
    :qid data_typing_intro_FStar.Integers.W64@tok))
  :named data_typing_intro_FStar.Integers.W64@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(27,4-27,6); use=FStar.Integers.fst(27,4-27,6)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Integers.W8 FStar.Integers.width)
    :pattern ((HasTypeFuel @u0 FStar.Integers.W8 FStar.Integers.width))
    :qid data_typing_intro_FStar.Integers.W8@tok))
  :named data_typing_intro_FStar.Integers.W8@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(32,4-32,13); use=FStar.Integers.fst(32,4-32,13)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Integers.Winfinite FStar.Integers.width)
    :pattern ((HasTypeFuel @u0 FStar.Integers.Winfinite FStar.Integers.width))
    :qid data_typing_intro_FStar.Integers.Winfinite@tok))
  :named data_typing_intro_FStar.Integers.Winfinite@tok))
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
;;; Fact-ids: Name FStar.Integers.uu___is_W128; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(31,4-31,8); use=FStar.Integers.fst(31,4-31,8)
  (forall ((@x0 Term))
   (! (= (FStar.Integers.uu___is_W128 @x0) (BoxBool (is-FStar.Integers.W128 @x0)))
    :pattern ((FStar.Integers.uu___is_W128 @x0))
    :qid disc_equation_FStar.Integers.W128))
  :named disc_equation_FStar.Integers.W128))
; Discriminator equation
;;; Fact-ids: Name FStar.Integers.uu___is_W16; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(28,4-28,7); use=FStar.Integers.fst(28,4-28,7)
  (forall ((@x0 Term))
   (! (= (FStar.Integers.uu___is_W16 @x0) (BoxBool (is-FStar.Integers.W16 @x0)))
    :pattern ((FStar.Integers.uu___is_W16 @x0))
    :qid disc_equation_FStar.Integers.W16))
  :named disc_equation_FStar.Integers.W16))
; Discriminator equation
;;; Fact-ids: Name FStar.Integers.uu___is_W32; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(29,4-29,7); use=FStar.Integers.fst(29,4-29,7)
  (forall ((@x0 Term))
   (! (= (FStar.Integers.uu___is_W32 @x0) (BoxBool (is-FStar.Integers.W32 @x0)))
    :pattern ((FStar.Integers.uu___is_W32 @x0))
    :qid disc_equation_FStar.Integers.W32))
  :named disc_equation_FStar.Integers.W32))
; Discriminator equation
;;; Fact-ids: Name FStar.Integers.uu___is_W64; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(30,4-30,7); use=FStar.Integers.fst(30,4-30,7)
  (forall ((@x0 Term))
   (! (= (FStar.Integers.uu___is_W64 @x0) (BoxBool (is-FStar.Integers.W64 @x0)))
    :pattern ((FStar.Integers.uu___is_W64 @x0))
    :qid disc_equation_FStar.Integers.W64))
  :named disc_equation_FStar.Integers.W64))
; Discriminator equation
;;; Fact-ids: Name FStar.Integers.uu___is_W8; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(27,4-27,6); use=FStar.Integers.fst(27,4-27,6)
  (forall ((@x0 Term))
   (! (= (FStar.Integers.uu___is_W8 @x0) (BoxBool (is-FStar.Integers.W8 @x0)))
    :pattern ((FStar.Integers.uu___is_W8 @x0))
    :qid disc_equation_FStar.Integers.W8))
  :named disc_equation_FStar.Integers.W8))
; Discriminator equation
;;; Fact-ids: Name FStar.Integers.uu___is_Winfinite; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(32,4-32,13); use=FStar.Integers.fst(32,4-32,13)
  (forall ((@x0 Term))
   (! (= (FStar.Integers.uu___is_Winfinite @x0) (BoxBool (is-FStar.Integers.Winfinite @x0)))
    :pattern ((FStar.Integers.uu___is_Winfinite @x0))
    :qid disc_equation_FStar.Integers.Winfinite))
  :named disc_equation_FStar.Integers.Winfinite))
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
; equality for proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= FStar.Integers.W128@tok FStar.Integers.W128) :named equality_tok_FStar.Integers.W128@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= FStar.Integers.W16@tok FStar.Integers.W16) :named equality_tok_FStar.Integers.W16@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= FStar.Integers.W32@tok FStar.Integers.W32) :named equality_tok_FStar.Integers.W32@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= FStar.Integers.W64@tok FStar.Integers.W64) :named equality_tok_FStar.Integers.W64@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= FStar.Integers.W8@tok FStar.Integers.W8) :named equality_tok_FStar.Integers.W8@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= FStar.Integers.Winfinite@tok FStar.Integers.Winfinite)
  :named equality_tok_FStar.Integers.Winfinite@tok))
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
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Pervasives.Native.option@tok @u0)))
    :pattern ((FStar.Pervasives.Native.option@tok @u0))
    :qid fresh_token_FStar.Pervasives.Native.option@tok))
  :named fresh_token_FStar.Pervasives.Native.option@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(26,5-26,10); use=FStar.Integers.fst(26,5-26,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Integers.width)
     (or
      (is-FStar.Integers.W8 @x1)
      (is-FStar.Integers.W16 @x1)
      (is-FStar.Integers.W32 @x1)
      (is-FStar.Integers.W64 @x1)
      (is-FStar.Integers.W128 @x1)
      (is-FStar.Integers.Winfinite @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Integers.width))
    :qid fuel_guarded_inversion_FStar.Integers.width))
  :named fuel_guarded_inversion_FStar.Integers.width))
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
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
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
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (HasType FStar.Integers.width (Tm_type U_zero)) :named kinding_FStar.Integers.width@tok))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Integers.uu___is_W128; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(31,4-31,8); use=FStar.Integers.fst(31,4-31,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Integers.width)
     (HasType (FStar.Integers.uu___is_W128 @x0) Prims.bool))
    :pattern ((FStar.Integers.uu___is_W128 @x0))
    :qid typing_FStar.Integers.uu___is_W128))
  :named typing_FStar.Integers.uu___is_W128))
; free var typing
;;; Fact-ids: Name FStar.Integers.uu___is_W16; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(28,4-28,7); use=FStar.Integers.fst(28,4-28,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Integers.width)
     (HasType (FStar.Integers.uu___is_W16 @x0) Prims.bool))
    :pattern ((FStar.Integers.uu___is_W16 @x0))
    :qid typing_FStar.Integers.uu___is_W16))
  :named typing_FStar.Integers.uu___is_W16))
; free var typing
;;; Fact-ids: Name FStar.Integers.uu___is_W32; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(29,4-29,7); use=FStar.Integers.fst(29,4-29,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Integers.width)
     (HasType (FStar.Integers.uu___is_W32 @x0) Prims.bool))
    :pattern ((FStar.Integers.uu___is_W32 @x0))
    :qid typing_FStar.Integers.uu___is_W32))
  :named typing_FStar.Integers.uu___is_W32))
; free var typing
;;; Fact-ids: Name FStar.Integers.uu___is_W64; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(30,4-30,7); use=FStar.Integers.fst(30,4-30,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Integers.width)
     (HasType (FStar.Integers.uu___is_W64 @x0) Prims.bool))
    :pattern ((FStar.Integers.uu___is_W64 @x0))
    :qid typing_FStar.Integers.uu___is_W64))
  :named typing_FStar.Integers.uu___is_W64))
; free var typing
;;; Fact-ids: Name FStar.Integers.uu___is_W8; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(27,4-27,6); use=FStar.Integers.fst(27,4-27,6)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Integers.width)
     (HasType (FStar.Integers.uu___is_W8 @x0) Prims.bool))
    :pattern ((FStar.Integers.uu___is_W8 @x0))
    :qid typing_FStar.Integers.uu___is_W8))
  :named typing_FStar.Integers.uu___is_W8))
; free var typing
;;; Fact-ids: Name FStar.Integers.uu___is_Winfinite; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(32,4-32,13); use=FStar.Integers.fst(32,4-32,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Integers.width)
     (HasType (FStar.Integers.uu___is_Winfinite @x0) Prims.bool))
    :pattern ((FStar.Integers.uu___is_Winfinite @x0))
    :qid typing_FStar.Integers.uu___is_Winfinite))
  :named typing_FStar.Integers.uu___is_Winfinite))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
; free var typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named typing_Prims.eqtype))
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
;;; Fact-ids: Name Prims.hasEq; Namespace Prims
(assert
 (! ;; def=Prims.fst(86,5-86,10); use=Prims.fst(86,5-86,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (Prims.hasEq @u0 @x1) Prims.prop))
    :pattern ((Prims.hasEq @u0 @x1))
    :qid typing_Prims.hasEq))
  :named typing_Prims.hasEq))
; free var typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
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
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (HasType FStar.Integers.W128@tok FStar.Integers.width) :named typing_tok_FStar.Integers.W128@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (HasType FStar.Integers.W16@tok FStar.Integers.width) :named typing_tok_FStar.Integers.W16@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (HasType FStar.Integers.W32@tok FStar.Integers.width) :named typing_tok_FStar.Integers.W32@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (HasType FStar.Integers.W64@tok FStar.Integers.width) :named typing_tok_FStar.Integers.W64@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (HasType FStar.Integers.W8@tok FStar.Integers.width) :named typing_tok_FStar.Integers.W8@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (HasType FStar.Integers.Winfinite@tok FStar.Integers.width)
  :named typing_tok_FStar.Integers.Winfinite@tok))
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
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: FStar.Integers.width).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (FStar.Pervasives.Native.option Prims.int)).
;     (forall (x: FStar.Pervasives.Native.option Prims.int). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(W8? _) /\ ~(W16? _) /\ ~(W32? _) /\ ~(W64? _) /\ ~(W128? _) /\ ~(Winfinite? _) ==>
;     Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let nat_of_width’
(push) ;; push{0
; <fuel='0' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 FStar.Integers.width)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero (FStar.Pervasives.Native.option U_zero Prims.int)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.Integers.fst(35,19-41,21)
          (forall ((@x2 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.Integers.fst(35,19-41,21)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.Integers.fst(35,19-41,21)
             (ApplyTT @x1 @x2))
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.2))
          ;; def=FStar.Integers.fst(35,19-41,21); use=FStar.Integers.fst(35,19-41,21)
          (not
           ;; def=FStar.Integers.fst(35,19-41,21); use=FStar.Integers.fst(35,19-41,21)
           (BoxBool_proj_0 (FStar.Integers.uu___is_W8 @x0)))
          ;; def=FStar.Integers.fst(35,19-41,21); use=FStar.Integers.fst(35,19-41,21)
          (not
           ;; def=FStar.Integers.fst(35,19-41,21); use=FStar.Integers.fst(35,19-41,21)
           (BoxBool_proj_0 (FStar.Integers.uu___is_W16 @x0)))
          ;; def=FStar.Integers.fst(35,19-41,21); use=FStar.Integers.fst(35,19-41,21)
          (not
           ;; def=FStar.Integers.fst(35,19-41,21); use=FStar.Integers.fst(35,19-41,21)
           (BoxBool_proj_0 (FStar.Integers.uu___is_W32 @x0)))
          ;; def=FStar.Integers.fst(35,19-41,21); use=FStar.Integers.fst(35,19-41,21)
          (not
           ;; def=FStar.Integers.fst(35,19-41,21); use=FStar.Integers.fst(35,19-41,21)
           (BoxBool_proj_0 (FStar.Integers.uu___is_W64 @x0)))
          ;; def=FStar.Integers.fst(35,19-41,21); use=FStar.Integers.fst(35,19-41,21)
          (not
           ;; def=FStar.Integers.fst(35,19-41,21); use=FStar.Integers.fst(35,19-41,21)
           (BoxBool_proj_0 (FStar.Integers.uu___is_W128 @x0)))
          ;; def=FStar.Integers.fst(35,19-41,21); use=FStar.Integers.fst(35,19-41,21)
          (not
           ;; def=FStar.Integers.fst(35,19-41,21); use=FStar.Integers.fst(35,19-41,21)
           (BoxBool_proj_0 (FStar.Integers.uu___is_Winfinite @x0))))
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

; QUERY ID: (FStar.Integers.nat_of_width, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (w: FStar.Integers.width).
;   (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;   Prims.hasEq FStar.Integers.width
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let fixed_width’
(push) ;; push{0
; <fuel='0' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 FStar.Integers.width)
      ;; def=Prims.fst(90,23-90,30); use=FStar.Integers.fst(43,26-43,27)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.Integers.fst(43,26-43,27)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.Integers.fst(43,26-43,27)
        (Prims.hasEq U_zero FStar.Integers.width))))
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

; QUERY ID: (FStar.Integers.fixed_width, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Integers.fixed_width () Term)
(declare-fun FStar.Integers.nat_of_width (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_refine_d12d61266a2f2128b6a00b00566f8446 () Term)
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for FStar.Integers.fixed_width
;;; Fact-ids: Name FStar.Integers.fixed_width; Namespace FStar.Integers
(assert
 (! (= FStar.Integers.fixed_width Tm_refine_d12d61266a2f2128b6a00b00566f8446)
  :named equation_FStar.Integers.fixed_width))
; Equation for FStar.Integers.nat_of_width
;;; Fact-ids: Name FStar.Integers.nat_of_width; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(35,4-35,16); use=FStar.Integers.fst(35,4-35,16)
  (forall ((@x0 Term))
   (! (=
     (FStar.Integers.nat_of_width @x0)
     (let ((@lb1 @x0))
      (ite
       (is-FStar.Integers.W8 @lb1)
       (FStar.Pervasives.Native.Some U_zero Prims.int (BoxInt 8))
       (ite
        (is-FStar.Integers.W16 @lb1)
        (FStar.Pervasives.Native.Some U_zero Prims.int (BoxInt 16))
        (ite
         (is-FStar.Integers.W32 @lb1)
         (FStar.Pervasives.Native.Some U_zero Prims.int (BoxInt 32))
         (ite
          (is-FStar.Integers.W64 @lb1)
          (FStar.Pervasives.Native.Some U_zero Prims.int (BoxInt 64))
          (ite
           (is-FStar.Integers.W128 @lb1)
           (FStar.Pervasives.Native.Some U_zero Prims.int (BoxInt 128))
           (ite
            (is-FStar.Integers.Winfinite @lb1)
            (FStar.Pervasives.Native.None U_zero Prims.int)
            Tm_unit))))))))
    :pattern ((FStar.Integers.nat_of_width @x0))
    :qid equation_FStar.Integers.nat_of_width))
  :named equation_FStar.Integers.nat_of_width))
; function token typing
;;; Fact-ids: Name FStar.Integers.fixed_width; Namespace FStar.Integers
(assert
 (! (HasType FStar.Integers.fixed_width (Tm_type U_zero))
  :named function_token_typing_FStar.Integers.fixed_width))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; haseq for Tm_refine_d12d61266a2f2128b6a00b00566f8446
;;; Fact-ids: Name FStar.Integers.fixed_width; Namespace FStar.Integers
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_d12d61266a2f2128b6a00b00566f8446))
   (Valid (Prims.hasEq U_zero FStar.Integers.width)))
  :named haseqTm_refine_d12d61266a2f2128b6a00b00566f8446))
; refinement_interpretation
;;; Fact-ids: Name FStar.Integers.fixed_width; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(43,18-43,41); use=FStar.Integers.fst(43,18-43,41)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_d12d61266a2f2128b6a00b00566f8446)
     (and
      (HasTypeFuel @u0 @x1 FStar.Integers.width)
      ;; def=FStar.Integers.fst(43,26-43,40); use=FStar.Integers.fst(43,26-43,40)
      (not (= @x1 FStar.Integers.Winfinite@tok))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_d12d61266a2f2128b6a00b00566f8446))
    :qid refinement_interpretation_Tm_refine_d12d61266a2f2128b6a00b00566f8446))
  :named refinement_interpretation_Tm_refine_d12d61266a2f2128b6a00b00566f8446))
; refinement kinding
;;; Fact-ids: Name FStar.Integers.fixed_width; Namespace FStar.Integers
(assert
 (! (HasType Tm_refine_d12d61266a2f2128b6a00b00566f8446 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_d12d61266a2f2128b6a00b00566f8446))
; free var typing
;;; Fact-ids: Name FStar.Integers.fixed_width; Namespace FStar.Integers
(assert
 (! (HasType FStar.Integers.fixed_width (Tm_type U_zero)) :named typing_FStar.Integers.fixed_width))
; free var typing
;;; Fact-ids: Name FStar.Integers.nat_of_width; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(35,4-35,16); use=FStar.Integers.fst(35,4-35,16)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Integers.width)
     (HasType (FStar.Integers.nat_of_width @x0) (FStar.Pervasives.Native.option U_zero Prims.int)))
    :pattern ((FStar.Integers.nat_of_width @x0))
    :qid typing_FStar.Integers.nat_of_width))
  :named typing_FStar.Integers.nat_of_width))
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
(declare-fun label_1 () Bool)
; Encoding query formula : forall (w: FStar.Integers.fixed_width).
;   (* - Could not prove post-condition *) ~(Some? (FStar.Integers.nat_of_width w)) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let nat_of_fixed_width’
(push) ;; push{0
; <fuel='0' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 FStar.Integers.fixed_width)
       ;; def=FStar.Integers.fst(47,8-47,22); use=FStar.Integers.fst(47,8-47,22)
       (not
        ;; def=FStar.Integers.fst(47,8-47,22); use=FStar.Integers.fst(47,8-47,22)
        (BoxBool_proj_0
         (FStar.Pervasives.Native.uu___is_Some U_zero Prims.int (FStar.Integers.nat_of_width @x0)))))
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

; QUERY ID: (FStar.Integers.nat_of_fixed_width, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(push) ;; push{2
; Constructor
(declare-fun FStar.Integers.Signed (Term) Term)
; Projector
(declare-fun FStar.Integers.Signed_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Integers.Unsigned (Term) Term)
; Projector
(declare-fun FStar.Integers.Unsigned_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Integers.signed_width () Term)
; Discriminator definition
(define-fun is-FStar.Integers.Signed ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 195)
  (= __@x0 (FStar.Integers.Signed (FStar.Integers.Signed_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Integers.Unsigned ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 200)
  (= __@x0 (FStar.Integers.Unsigned (FStar.Integers.Unsigned_@_0 __@x0)))))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(51,4-51,10); use=FStar.Integers.fst(51,4-51,10)
  (forall ((@x0 Term))
   (! (= 195 (Term_constr_id (FStar.Integers.Signed @x0)))
    :pattern ((FStar.Integers.Signed @x0))
    :qid constructor_distinct_FStar.Integers.Signed))
  :named constructor_distinct_FStar.Integers.Signed))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
  (forall ((@x0 Term))
   (! (= 200 (Term_constr_id (FStar.Integers.Unsigned @x0)))
    :pattern ((FStar.Integers.Unsigned @x0))
    :qid constructor_distinct_FStar.Integers.Unsigned))
  :named constructor_distinct_FStar.Integers.Unsigned))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! (= 189 (Term_constr_id FStar.Integers.signed_width))
  :named constructor_distinct_FStar.Integers.signed_width))
; data constructor typing elim
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(51,4-51,10); use=FStar.Integers.fst(51,4-51,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Integers.Signed @x1) FStar.Integers.signed_width)
     (HasTypeFuel @u0 @x1 FStar.Integers.width))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.Integers.Signed @x1) FStar.Integers.signed_width))
    :qid data_elim_FStar.Integers.Signed))
  :named data_elim_FStar.Integers.Signed))
; data constructor typing elim
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Integers.Unsigned @x1) FStar.Integers.signed_width)
     (HasTypeFuel @u0 @x1 FStar.Integers.fixed_width))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.Integers.Unsigned @x1) FStar.Integers.signed_width))
    :qid data_elim_FStar.Integers.Unsigned))
  :named data_elim_FStar.Integers.Unsigned))
; data constructor typing intro
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(51,4-51,10); use=FStar.Integers.fst(51,4-51,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Integers.width)
     (HasTypeFuel @u0 (FStar.Integers.Signed @x1) FStar.Integers.signed_width))
    :pattern ((HasTypeFuel @u0 (FStar.Integers.Signed @x1) FStar.Integers.signed_width))
    :qid data_typing_intro_FStar.Integers.Signed@tok))
  :named data_typing_intro_FStar.Integers.Signed@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Integers.fixed_width)
     (HasTypeFuel @u0 (FStar.Integers.Unsigned @x1) FStar.Integers.signed_width))
    :pattern ((HasTypeFuel @u0 (FStar.Integers.Unsigned @x1) FStar.Integers.signed_width))
    :qid data_typing_intro_FStar.Integers.Unsigned@tok))
  :named data_typing_intro_FStar.Integers.Unsigned@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(50,5-50,17); use=FStar.Integers.fst(50,5-50,17)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Integers.signed_width)
     (or (is-FStar.Integers.Signed @x1) (is-FStar.Integers.Unsigned @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Integers.signed_width))
    :qid fuel_guarded_inversion_FStar.Integers.signed_width))
  :named fuel_guarded_inversion_FStar.Integers.signed_width))
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! (HasType FStar.Integers.signed_width (Tm_type U_zero))
  :named kinding_FStar.Integers.signed_width@tok))
; Projection inverse
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(51,4-51,10); use=FStar.Integers.fst(51,4-51,10)
  (forall ((@x0 Term))
   (! (= (FStar.Integers.Signed_@_0 (FStar.Integers.Signed @x0)) @x0)
    :pattern ((FStar.Integers.Signed @x0))
    :qid projection_inverse_FStar.Integers.Signed_@_0))
  :named projection_inverse_FStar.Integers.Signed_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
  (forall ((@x0 Term))
   (! (= (FStar.Integers.Unsigned_@_0 (FStar.Integers.Unsigned @x0)) @x0)
    :pattern ((FStar.Integers.Unsigned @x0))
    :qid projection_inverse_FStar.Integers.Unsigned_@_0))
  :named projection_inverse_FStar.Integers.Unsigned_@_0))
; subterm ordering
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(51,4-51,10); use=FStar.Integers.fst(51,4-51,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Integers.Signed @x1) FStar.Integers.signed_width)
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.Integers.Signed @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.Integers.Signed @x1) FStar.Integers.signed_width))
    :qid subterm_ordering_FStar.Integers.Signed))
  :named subterm_ordering_FStar.Integers.Signed))
; subterm ordering
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Integers.Unsigned @x1) FStar.Integers.signed_width)
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.Integers.Unsigned @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.Integers.Unsigned @x1) FStar.Integers.signed_width))
    :qid subterm_ordering_FStar.Integers.Unsigned))
  :named subterm_ordering_FStar.Integers.Unsigned))
(push) ;; push{3
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : Prims.hasEq FStar.Integers.signed_width ==>
; (forall (_0: FStar.Integers.width).
;     (* - Failed to prove that the type\n    ‘FStar.Integers.signed_width’\n    supports decidable equality because of this argument.\n  - Add either the ‘noeq’ or ‘unopteq’ qualifier *)
;     Prims.hasEq FStar.Integers.width) /\
; (forall (_0: FStar.Integers.fixed_width).
;     (* - Failed to prove that the type\n    ‘FStar.Integers.signed_width’\n    supports decidable equality because of this argument.\n  - Add either the ‘noeq’ or ‘unopteq’ qualifier *)
;     Prims.hasEq FStar.Integers.fixed_width)
; Context: While encoding a query
; While typechecking the top-level declaration ‘type FStar.Integers.signed_width’
(push) ;; push{0
; <fuel='0' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (implies
    ;; def=FStar.Integers.fst(50,0-52,27); use=FStar.Integers.fst(50,0-52,27)
    (Valid
     ;; def=FStar.Integers.fst(50,0-52,27); use=FStar.Integers.fst(50,0-52,27)
     (Prims.hasEq U_zero FStar.Integers.signed_width))
    ;; def=FStar.Integers.fst(50,0-52,27); use=FStar.Integers.fst(50,0-52,27)
    (and
     ;; def=FStar.Integers.fst(50,0-52,27); use=FStar.Integers.fst(50,0-52,27)
     (forall ((@x0 Term))
      (! (implies
        (HasType @x0 FStar.Integers.width)
        ;; def=FStar.Integers.fst(50,0-52,27); use=FStar.Integers.fst(51,14-51,19)
        (or
         label_1
         ;; def=FStar.Integers.fst(50,0-52,27); use=FStar.Integers.fst(50,0-52,27)
         (Valid
          ;; def=FStar.Integers.fst(50,0-52,27); use=FStar.Integers.fst(50,0-52,27)
          (Prims.hasEq U_zero FStar.Integers.width))))
       :qid @query))
     ;; def=FStar.Integers.fst(50,0-52,27); use=FStar.Integers.fst(50,0-52,27)
     (forall ((@x0 Term))
      (! (implies
        (HasType @x0 FStar.Integers.fixed_width)
        ;; def=FStar.Integers.fst(50,0-52,27); use=FStar.Integers.fst(52,16-52,27)
        (or
         label_2
         ;; def=FStar.Integers.fst(50,0-52,27); use=FStar.Integers.fst(50,0-52,27)
         (Valid
          ;; def=FStar.Integers.fst(50,0-52,27); use=FStar.Integers.fst(50,0-52,27)
          (Prims.hasEq U_zero FStar.Integers.fixed_width))))
       :qid @query.1)))))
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

; QUERY ID: (FStar.Integers.signed_width, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 3}pop
(pop) ;; 2}pop
(pop) ;; 1}pop
; Constructor
(declare-fun FStar.Integers.Signed (Term) Term)
; Projector
(declare-fun FStar.Integers.Signed_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Integers.Unsigned (Term) Term)
; Projector
(declare-fun FStar.Integers.Unsigned_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Integers.signed_width () Term)
(declare-fun FStar.Integers.uu___is_Signed (Term) Term)
(declare-fun Tm_refine_ea7f6e9ec725a09c7762463f27eda59c () Term)
; Discriminator definition
(define-fun is-FStar.Integers.Signed ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 210)
  (= __@x0 (FStar.Integers.Signed (FStar.Integers.Signed_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Integers.Unsigned ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 215)
  (= __@x0 (FStar.Integers.Unsigned (FStar.Integers.Unsigned_@_0 __@x0)))))
; Assumption: FStar.Integers.signed_width__uu___haseq
;;; Fact-ids: Name FStar.Integers.signed_width__uu___haseq; Namespace FStar.Integers
(assert
 (! (Valid (Prims.hasEq U_zero FStar.Integers.signed_width))
  :named assumption_FStar.Integers.signed_width__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(51,4-51,10); use=FStar.Integers.fst(51,4-51,10)
  (forall ((@x0 Term))
   (! (= 210 (Term_constr_id (FStar.Integers.Signed @x0)))
    :pattern ((FStar.Integers.Signed @x0))
    :qid constructor_distinct_FStar.Integers.Signed))
  :named constructor_distinct_FStar.Integers.Signed))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
  (forall ((@x0 Term))
   (! (= 215 (Term_constr_id (FStar.Integers.Unsigned @x0)))
    :pattern ((FStar.Integers.Unsigned @x0))
    :qid constructor_distinct_FStar.Integers.Unsigned))
  :named constructor_distinct_FStar.Integers.Unsigned))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! (= 204 (Term_constr_id FStar.Integers.signed_width))
  :named constructor_distinct_FStar.Integers.signed_width))
; data constructor typing elim
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(51,4-51,10); use=FStar.Integers.fst(51,4-51,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Integers.Signed @x1) FStar.Integers.signed_width)
     (HasTypeFuel @u0 @x1 FStar.Integers.width))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.Integers.Signed @x1) FStar.Integers.signed_width))
    :qid data_elim_FStar.Integers.Signed))
  :named data_elim_FStar.Integers.Signed))
; data constructor typing elim
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Integers.Unsigned @x1) FStar.Integers.signed_width)
     (HasTypeFuel @u0 @x1 FStar.Integers.fixed_width))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.Integers.Unsigned @x1) FStar.Integers.signed_width))
    :qid data_elim_FStar.Integers.Unsigned))
  :named data_elim_FStar.Integers.Unsigned))
; data constructor typing intro
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(51,4-51,10); use=FStar.Integers.fst(51,4-51,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Integers.width)
     (HasTypeFuel @u0 (FStar.Integers.Signed @x1) FStar.Integers.signed_width))
    :pattern ((HasTypeFuel @u0 (FStar.Integers.Signed @x1) FStar.Integers.signed_width))
    :qid data_typing_intro_FStar.Integers.Signed@tok))
  :named data_typing_intro_FStar.Integers.Signed@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Integers.fixed_width)
     (HasTypeFuel @u0 (FStar.Integers.Unsigned @x1) FStar.Integers.signed_width))
    :pattern ((HasTypeFuel @u0 (FStar.Integers.Unsigned @x1) FStar.Integers.signed_width))
    :qid data_typing_intro_FStar.Integers.Unsigned@tok))
  :named data_typing_intro_FStar.Integers.Unsigned@tok))
; Discriminator equation
;;; Fact-ids: Name FStar.Integers.uu___is_Signed; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(51,4-51,10); use=FStar.Integers.fst(51,4-51,10)
  (forall ((@x0 Term))
   (! (= (FStar.Integers.uu___is_Signed @x0) (BoxBool (is-FStar.Integers.Signed @x0)))
    :pattern ((FStar.Integers.uu___is_Signed @x0))
    :qid disc_equation_FStar.Integers.Signed))
  :named disc_equation_FStar.Integers.Signed))
; inversion axiom
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(50,5-50,17); use=FStar.Integers.fst(50,5-50,17)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Integers.signed_width)
     (or (is-FStar.Integers.Signed @x1) (is-FStar.Integers.Unsigned @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Integers.signed_width))
    :qid fuel_guarded_inversion_FStar.Integers.signed_width))
  :named fuel_guarded_inversion_FStar.Integers.signed_width))
; haseq for Tm_refine_ea7f6e9ec725a09c7762463f27eda59c
;;; Fact-ids: Name FStar.Integers.__proj__Signed__item___0; Namespace FStar.Integers
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_ea7f6e9ec725a09c7762463f27eda59c))
   (Valid (Prims.hasEq U_zero FStar.Integers.signed_width)))
  :named haseqTm_refine_ea7f6e9ec725a09c7762463f27eda59c))
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! (HasType FStar.Integers.signed_width (Tm_type U_zero))
  :named kinding_FStar.Integers.signed_width@tok))
; Projection inverse
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(51,4-51,10); use=FStar.Integers.fst(51,4-51,10)
  (forall ((@x0 Term))
   (! (= (FStar.Integers.Signed_@_0 (FStar.Integers.Signed @x0)) @x0)
    :pattern ((FStar.Integers.Signed @x0))
    :qid projection_inverse_FStar.Integers.Signed_@_0))
  :named projection_inverse_FStar.Integers.Signed_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
  (forall ((@x0 Term))
   (! (= (FStar.Integers.Unsigned_@_0 (FStar.Integers.Unsigned @x0)) @x0)
    :pattern ((FStar.Integers.Unsigned @x0))
    :qid projection_inverse_FStar.Integers.Unsigned_@_0))
  :named projection_inverse_FStar.Integers.Unsigned_@_0))
; refinement_interpretation
;;; Fact-ids: Name FStar.Integers.__proj__Signed__item___0; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(51,4-51,10); use=FStar.Integers.fst(51,4-51,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_ea7f6e9ec725a09c7762463f27eda59c)
     (and
      (HasTypeFuel @u0 @x1 FStar.Integers.signed_width)
      ;; def=FStar.Integers.fst(51,4-51,10); use=FStar.Integers.fst(51,4-51,10)
      (BoxBool_proj_0 (FStar.Integers.uu___is_Signed @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_ea7f6e9ec725a09c7762463f27eda59c))
    :qid refinement_interpretation_Tm_refine_ea7f6e9ec725a09c7762463f27eda59c))
  :named refinement_interpretation_Tm_refine_ea7f6e9ec725a09c7762463f27eda59c))
; refinement kinding
;;; Fact-ids: Name FStar.Integers.__proj__Signed__item___0; Namespace FStar.Integers
(assert
 (! (HasType Tm_refine_ea7f6e9ec725a09c7762463f27eda59c (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_ea7f6e9ec725a09c7762463f27eda59c))
; subterm ordering
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(51,4-51,10); use=FStar.Integers.fst(51,4-51,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Integers.Signed @x1) FStar.Integers.signed_width)
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.Integers.Signed @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.Integers.Signed @x1) FStar.Integers.signed_width))
    :qid subterm_ordering_FStar.Integers.Signed))
  :named subterm_ordering_FStar.Integers.Signed))
; subterm ordering
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Integers.Unsigned @x1) FStar.Integers.signed_width)
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.Integers.Unsigned @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.Integers.Unsigned @x1) FStar.Integers.signed_width))
    :qid subterm_ordering_FStar.Integers.Unsigned))
  :named subterm_ordering_FStar.Integers.Unsigned))
; free var typing
;;; Fact-ids: Name FStar.Integers.uu___is_Signed; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(51,4-51,10); use=FStar.Integers.fst(51,4-51,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Integers.signed_width)
     (HasType (FStar.Integers.uu___is_Signed @x0) Prims.bool))
    :pattern ((FStar.Integers.uu___is_Signed @x0))
    :qid typing_FStar.Integers.uu___is_Signed))
  :named typing_FStar.Integers.uu___is_Signed))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Integers.signed_width{Signed? _}).
;   (* - Could not prove post-condition *) ~(Signed? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Signed__item___0’
(push) ;; push{0
; <fuel='0' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 Tm_refine_ea7f6e9ec725a09c7762463f27eda59c)
       ;; def=FStar.Integers.fst(51,4-51,10); use=FStar.Integers.fst(51,4-51,10)
       (not
        ;; def=FStar.Integers.fst(51,4-51,10); use=FStar.Integers.fst(51,4-51,10)
        (BoxBool_proj_0 (FStar.Integers.uu___is_Signed @x0))))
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

; QUERY ID: (FStar.Integers.__proj__Signed__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Integers.uu___is_Unsigned (Term) Term)
(declare-fun Tm_refine_1a740a9f8cbf46a0601ff7b7099651c9 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Integers.uu___is_Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
  (forall ((@x0 Term))
   (! (= (FStar.Integers.uu___is_Unsigned @x0) (BoxBool (is-FStar.Integers.Unsigned @x0)))
    :pattern ((FStar.Integers.uu___is_Unsigned @x0))
    :qid disc_equation_FStar.Integers.Unsigned))
  :named disc_equation_FStar.Integers.Unsigned))
; haseq for Tm_refine_1a740a9f8cbf46a0601ff7b7099651c9
;;; Fact-ids: Name FStar.Integers.__proj__Unsigned__item___0; Namespace FStar.Integers
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_1a740a9f8cbf46a0601ff7b7099651c9))
   (Valid (Prims.hasEq U_zero FStar.Integers.signed_width)))
  :named haseqTm_refine_1a740a9f8cbf46a0601ff7b7099651c9))
; refinement_interpretation
;;; Fact-ids: Name FStar.Integers.__proj__Unsigned__item___0; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_1a740a9f8cbf46a0601ff7b7099651c9)
     (and
      (HasTypeFuel @u0 @x1 FStar.Integers.signed_width)
      ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
      (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_1a740a9f8cbf46a0601ff7b7099651c9))
    :qid refinement_interpretation_Tm_refine_1a740a9f8cbf46a0601ff7b7099651c9))
  :named refinement_interpretation_Tm_refine_1a740a9f8cbf46a0601ff7b7099651c9))
; refinement kinding
;;; Fact-ids: Name FStar.Integers.__proj__Unsigned__item___0; Namespace FStar.Integers
(assert
 (! (HasType Tm_refine_1a740a9f8cbf46a0601ff7b7099651c9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_1a740a9f8cbf46a0601ff7b7099651c9))
; free var typing
;;; Fact-ids: Name FStar.Integers.uu___is_Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Integers.signed_width)
     (HasType (FStar.Integers.uu___is_Unsigned @x0) Prims.bool))
    :pattern ((FStar.Integers.uu___is_Unsigned @x0))
    :qid typing_FStar.Integers.uu___is_Unsigned))
  :named typing_FStar.Integers.uu___is_Unsigned))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Integers.signed_width{Unsigned? _}).
;   (* - Could not prove post-condition *) ~(Unsigned? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Unsigned__item___0’
(push) ;; push{0
; <fuel='0' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 Tm_refine_1a740a9f8cbf46a0601ff7b7099651c9)
       ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
       (not
        ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
        (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x0))))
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

; QUERY ID: (FStar.Integers.__proj__Unsigned__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: FStar.Integers.signed_width).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post FStar.Integers.width).
;     (forall (x: FStar.Integers.width). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(Signed? _) /\ ~(Unsigned? _) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let width_of_sw’
(push) ;; push{0
; <fuel='0' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 FStar.Integers.signed_width)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero FStar.Integers.width))
          ;; def=Prims.fst(368,29-368,90); use=FStar.Integers.fst(55,18-57,19)
          (forall ((@x2 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.Integers.fst(55,18-57,19)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.Integers.fst(55,18-57,19)
             (ApplyTT @x1 @x2))
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.2))
          ;; def=FStar.Integers.fst(55,18-57,19); use=FStar.Integers.fst(55,18-57,19)
          (not
           ;; def=FStar.Integers.fst(55,18-57,19); use=FStar.Integers.fst(55,18-57,19)
           (BoxBool_proj_0 (FStar.Integers.uu___is_Signed @x0)))
          ;; def=FStar.Integers.fst(55,18-57,19); use=FStar.Integers.fst(55,18-57,19)
          (not
           ;; def=FStar.Integers.fst(55,18-57,19); use=FStar.Integers.fst(55,18-57,19)
           (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x0))))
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

; QUERY ID: (FStar.Integers.width_of_sw, 1)
; STATUS: unsat
