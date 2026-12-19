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

(declare-fun FStar.Char.char (Dummy_sort) Term)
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
(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Stubs.Reflection.Types.name (Dummy_sort) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Char (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Char_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_False () Term)
; data constructor proxy: FStar.Stubs.Reflection.V2.Data.C_False
(declare-fun FStar.Stubs.Reflection.V2.Data.C_False@tok () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Int (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Int_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Range (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Range_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Real (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Real_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Reflect (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Reflect_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Reify () Term)
; data constructor proxy: FStar.Stubs.Reflection.V2.Data.C_Reify
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Reify@tok () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_String (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_String_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_True () Term)
; data constructor proxy: FStar.Stubs.Reflection.V2.Data.C_True
(declare-fun FStar.Stubs.Reflection.V2.Data.C_True@tok () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Unit () Term)
; data constructor proxy: FStar.Stubs.Reflection.V2.Data.C_Unit
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Unit@tok () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_C_Char (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_C_False (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_C_Int (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_C_Range (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_C_Real (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_C_Reflect (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_C_Reify (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_C_String (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_C_True (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_C_Unit (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.vconst () Term)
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
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.string () Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Order.Eq ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 109) (= __@x0 FStar.Order.Eq)))
; Discriminator definition
(define-fun is-FStar.Order.Gt ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 111) (= __@x0 FStar.Order.Gt)))
; Discriminator definition
(define-fun is-FStar.Order.Lt ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 107) (= __@x0 FStar.Order.Lt)))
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
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_Char ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 142)
  (= __@x0 (FStar.Stubs.Reflection.V2.Data.C_Char (FStar.Stubs.Reflection.V2.Data.C_Char_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_False ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 118) (= __@x0 FStar.Stubs.Reflection.V2.Data.C_False)))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_Int ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 111)
  (= __@x0 (FStar.Stubs.Reflection.V2.Data.C_Int (FStar.Stubs.Reflection.V2.Data.C_Int_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_Range ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 125)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.C_Range (FStar.Stubs.Reflection.V2.Data.C_Range_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_Real ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 137)
  (= __@x0 (FStar.Stubs.Reflection.V2.Data.C_Real (FStar.Stubs.Reflection.V2.Data.C_Real_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_Reflect ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 132)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.C_Reflect (FStar.Stubs.Reflection.V2.Data.C_Reflect_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_Reify ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 130) (= __@x0 FStar.Stubs.Reflection.V2.Data.C_Reify)))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_String ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 120)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.C_String (FStar.Stubs.Reflection.V2.Data.C_String_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_True ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 116) (= __@x0 FStar.Stubs.Reflection.V2.Data.C_True)))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_Unit ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 109) (= __@x0 FStar.Stubs.Reflection.V2.Data.C_Unit)))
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
;;; Fact-ids: Name FStar.Char.char; Namespace FStar.Char
(assert
 (! ;; def=FStar.Char.fsti(33,4-33,8); use=FStar.Char.fsti(33,4-33,8)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.Char.char @u0)))
    :pattern ((FStar.Char.char @u0))
    :qid constructor_distinct_FStar.Char.char))
  :named constructor_distinct_FStar.Char.char))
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
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10); use=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10)
  (forall ((@x0 Term))
   (! (= 142 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.C_Char @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Char @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Char))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Char))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 118 (Term_constr_id FStar.Stubs.Reflection.V2.Data.C_False))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_False))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9); use=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9)
  (forall ((@x0 Term))
   (! (= 111 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.C_Int @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Int @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Int))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Int))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11); use=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11)
  (forall ((@x0 Term))
   (! (= 125 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.C_Range @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Range @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Range))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Range))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10); use=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10)
  (forall ((@x0 Term))
   (! (= 137 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.C_Real @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Real @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Real))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Real))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13); use=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13)
  (forall ((@x0 Term))
   (! (= 132 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.C_Reflect @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Reflect @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Reflect))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Reflect))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 130 (Term_constr_id FStar.Stubs.Reflection.V2.Data.C_Reify))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Reify))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12); use=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12)
  (forall ((@x0 Term))
   (! (= 120 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.C_String @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_String @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_String))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_String))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 116 (Term_constr_id FStar.Stubs.Reflection.V2.Data.C_True))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_True))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 109 (Term_constr_id FStar.Stubs.Reflection.V2.Data.C_Unit))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Unit))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 103 (Term_constr_id FStar.Stubs.Reflection.V2.Data.vconst))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.vconst))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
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
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10); use=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Char @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (HasTypeFuel @u0 @x1 (FStar.Char.char Dummy_value)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Char @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.C_Char))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.C_Char))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9); use=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Int @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (HasTypeFuel @u0 @x1 Prims.int))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Int @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.C_Int))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.C_Int))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11); use=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Range @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (HasTypeFuel @u0 @x1 (FStar.Range.range Dummy_value)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Range @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.C_Range))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.C_Range))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10); use=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Real @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (HasTypeFuel @u0 @x1 Prims.string))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Real @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.C_Real))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.C_Real))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13); use=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Reflect @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (HasTypeFuel @u0 @x1 (FStar.Stubs.Reflection.Types.name Dummy_value)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Reflect @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.C_Reflect))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.C_Reflect))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12); use=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_String @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (HasTypeFuel @u0 @x1 Prims.string))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_String @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.C_String))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.C_String))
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
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10); use=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Char.char Dummy_value))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.C_Char @x1)
      FStar.Stubs.Reflection.V2.Data.vconst))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.C_Char @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Char@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Char@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(31,4-31,11); use=FStar.Stubs.Reflection.V2.Data.fsti(31,4-31,11)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Stubs.Reflection.V2.Data.C_False FStar.Stubs.Reflection.V2.Data.vconst)
    :pattern
     ((HasTypeFuel @u0 FStar.Stubs.Reflection.V2.Data.C_False FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_False@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_False@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9); use=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Prims.int)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.C_Int @x1)
      FStar.Stubs.Reflection.V2.Data.vconst))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.C_Int @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Int@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Int@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11); use=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Range.range Dummy_value))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.C_Range @x1)
      FStar.Stubs.Reflection.V2.Data.vconst))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.C_Range @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Range@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Range@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10); use=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Prims.string)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.C_Real @x1)
      FStar.Stubs.Reflection.V2.Data.vconst))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.C_Real @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Real@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Real@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13); use=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Stubs.Reflection.Types.name Dummy_value))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.C_Reflect @x1)
      FStar.Stubs.Reflection.V2.Data.vconst))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.C_Reflect @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Reflect@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Reflect@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(34,4-34,11); use=FStar.Stubs.Reflection.V2.Data.fsti(34,4-34,11)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Stubs.Reflection.V2.Data.C_Reify FStar.Stubs.Reflection.V2.Data.vconst)
    :pattern
     ((HasTypeFuel @u0 FStar.Stubs.Reflection.V2.Data.C_Reify FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Reify@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Reify@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12); use=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Prims.string)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.C_String @x1)
      FStar.Stubs.Reflection.V2.Data.vconst))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.C_String @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_String@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_String@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(30,4-30,10); use=FStar.Stubs.Reflection.V2.Data.fsti(30,4-30,10)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Stubs.Reflection.V2.Data.C_True FStar.Stubs.Reflection.V2.Data.vconst)
    :pattern
     ((HasTypeFuel @u0 FStar.Stubs.Reflection.V2.Data.C_True FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_True@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_True@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(28,4-28,10); use=FStar.Stubs.Reflection.V2.Data.fsti(28,4-28,10)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Stubs.Reflection.V2.Data.C_Unit FStar.Stubs.Reflection.V2.Data.vconst)
    :pattern
     ((HasTypeFuel @u0 FStar.Stubs.Reflection.V2.Data.C_Unit FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Unit@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Unit@tok))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10); use=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_C_Char @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.C_Char @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_C_Char @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.C_Char))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.C_Char))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_C_False; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(31,4-31,11); use=FStar.Stubs.Reflection.V2.Data.fsti(31,4-31,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_C_False @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.C_False @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_C_False @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.C_False))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.C_False))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_C_Int; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9); use=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_C_Int @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.C_Int @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_C_Int @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.C_Int))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.C_Int))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_C_Range; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11); use=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_C_Range @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.C_Range @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_C_Range @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.C_Range))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.C_Range))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_C_Real; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10); use=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_C_Real @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.C_Real @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_C_Real @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.C_Real))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.C_Real))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13); use=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_C_Reflect @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.C_Reflect @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_C_Reflect @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.C_Reflect))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.C_Reflect))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_C_Reify; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(34,4-34,11); use=FStar.Stubs.Reflection.V2.Data.fsti(34,4-34,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_C_Reify @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.C_Reify @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_C_Reify @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.C_Reify))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.C_Reify))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_C_String; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12); use=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_C_String @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.C_String @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_C_String @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.C_String))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.C_String))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_C_True; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(30,4-30,10); use=FStar.Stubs.Reflection.V2.Data.fsti(30,4-30,10)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_C_True @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.C_True @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_C_True @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.C_True))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.C_True))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_C_Unit; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(28,4-28,10); use=FStar.Stubs.Reflection.V2.Data.fsti(28,4-28,10)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_C_Unit @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.C_Unit @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_C_Unit @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.C_Unit))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.C_Unit))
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
; equality for proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.C_False@tok FStar.Stubs.Reflection.V2.Data.C_False)
  :named equality_tok_FStar.Stubs.Reflection.V2.Data.C_False@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.C_Reify@tok FStar.Stubs.Reflection.V2.Data.C_Reify)
  :named equality_tok_FStar.Stubs.Reflection.V2.Data.C_Reify@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.C_True@tok FStar.Stubs.Reflection.V2.Data.C_True)
  :named equality_tok_FStar.Stubs.Reflection.V2.Data.C_True@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.C_Unit@tok FStar.Stubs.Reflection.V2.Data.C_Unit)
  :named equality_tok_FStar.Stubs.Reflection.V2.Data.C_Unit@tok))
; Equation for FStar.Stubs.Reflection.Types.name
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.name; Namespace FStar.Stubs.Reflection.Types
(assert
 (! ;; def=FStar.Stubs.Reflection.Types.fsti(37,5-37,9); use=FStar.Stubs.Reflection.Types.fsti(37,5-37,9)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.Stubs.Reflection.Types.fsti(37,5-37,9); use=FStar.Stubs.Reflection.Types.fsti(37,5-37,9)
     (FStar.Stubs.Reflection.Types.name @u0)
     (Prims.list U_zero Prims.string))
    :pattern
     (;; def=FStar.Stubs.Reflection.Types.fsti(37,5-37,9); use=FStar.Stubs.Reflection.Types.fsti(37,5-37,9)
      (FStar.Stubs.Reflection.Types.name @u0))
    :qid equation_FStar.Stubs.Reflection.Types.name))
  :named equation_FStar.Stubs.Reflection.Types.name))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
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
; inversion axiom
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(27,5-27,11); use=FStar.Stubs.Reflection.V2.Data.fsti(27,5-27,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Stubs.Reflection.V2.Data.vconst)
     (or
      (is-FStar.Stubs.Reflection.V2.Data.C_Unit @x1)
      (is-FStar.Stubs.Reflection.V2.Data.C_Int @x1)
      (is-FStar.Stubs.Reflection.V2.Data.C_True @x1)
      (is-FStar.Stubs.Reflection.V2.Data.C_False @x1)
      (is-FStar.Stubs.Reflection.V2.Data.C_String @x1)
      (is-FStar.Stubs.Reflection.V2.Data.C_Range @x1)
      (is-FStar.Stubs.Reflection.V2.Data.C_Reify @x1)
      (is-FStar.Stubs.Reflection.V2.Data.C_Reflect @x1)
      (is-FStar.Stubs.Reflection.V2.Data.C_Real @x1)
      (is-FStar.Stubs.Reflection.V2.Data.C_Char @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Stubs.Reflection.V2.Data.vconst))
    :qid fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.vconst))
  :named fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.vconst))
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
; function token typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named function_token_typing_Prims.string))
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
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (HasType FStar.Order.order (Tm_type U_zero)) :named kinding_FStar.Order.order@tok))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.vconst (Tm_type U_zero))
  :named kinding_FStar.Stubs.Reflection.V2.Data.vconst@tok))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10); use=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10)
  (forall ((@x0 Term))
   (! (= (FStar.Stubs.Reflection.V2.Data.C_Char_@_0 (FStar.Stubs.Reflection.V2.Data.C_Char @x0)) @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Char @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Char_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Char_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9); use=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9)
  (forall ((@x0 Term))
   (! (= (FStar.Stubs.Reflection.V2.Data.C_Int_@_0 (FStar.Stubs.Reflection.V2.Data.C_Int @x0)) @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Int @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Int_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Int_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11); use=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.C_Range_@_0 (FStar.Stubs.Reflection.V2.Data.C_Range @x0))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Range @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Range_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Range_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10); use=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10)
  (forall ((@x0 Term))
   (! (= (FStar.Stubs.Reflection.V2.Data.C_Real_@_0 (FStar.Stubs.Reflection.V2.Data.C_Real @x0)) @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Real @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Real_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Real_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13); use=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.C_Reflect_@_0 (FStar.Stubs.Reflection.V2.Data.C_Reflect @x0))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Reflect @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Reflect_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Reflect_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12); use=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.C_String_@_0 (FStar.Stubs.Reflection.V2.Data.C_String @x0))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_String @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_String_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_String_@_0))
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
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10); use=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Char @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.C_Char @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Char @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Char))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Char))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9); use=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Int @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.C_Int @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Int @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Int))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Int))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11); use=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Range @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.C_Range @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Range @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Range))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Range))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10); use=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Real @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.C_Real @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Real @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Real))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Real))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13); use=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Reflect @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.C_Reflect @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Reflect @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Reflect))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Reflect))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12); use=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_String @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.C_String @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_String @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_String))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_String))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Char.char; Namespace FStar.Char
(assert
 (! ;; def=FStar.Char.fsti(33,4-33,8); use=FStar.Char.fsti(33,4-33,8)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Char.char @u0) Prims.eqtype)
    :pattern ((FStar.Char.char @u0))
    :qid typing_FStar.Char.char))
  :named typing_FStar.Char.char))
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
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! ;; def=FStar.Range.fsti(30,4-30,9); use=FStar.Range.fsti(30,4-30,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Range.range @u0) Prims.eqtype)
    :pattern ((FStar.Range.range @u0))
    :qid typing_FStar.Range.range))
  :named typing_FStar.Range.range))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.name; Namespace FStar.Stubs.Reflection.Types
(assert
 (! ;; def=FStar.Stubs.Reflection.Types.fsti(37,5-37,9); use=FStar.Stubs.Reflection.Types.fsti(37,5-37,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Stubs.Reflection.Types.name @u0) Prims.eqtype)
    :pattern ((FStar.Stubs.Reflection.Types.name @u0))
    :qid typing_FStar.Stubs.Reflection.Types.name))
  :named typing_FStar.Stubs.Reflection.Types.name))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10); use=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.vconst)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_C_Char @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_C_Char @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_C_Char))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_C_Char))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_C_False; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(31,4-31,11); use=FStar.Stubs.Reflection.V2.Data.fsti(31,4-31,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.vconst)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_C_False @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_C_False @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_C_False))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_C_False))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_C_Int; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9); use=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.vconst)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_C_Int @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_C_Int @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_C_Int))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_C_Int))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_C_Range; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11); use=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.vconst)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_C_Range @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_C_Range @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_C_Range))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_C_Range))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_C_Real; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10); use=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.vconst)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_C_Real @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_C_Real @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_C_Real))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_C_Real))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13); use=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.vconst)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_C_Reflect @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_C_Reflect @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_C_Reflect))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_C_Reflect))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_C_Reify; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(34,4-34,11); use=FStar.Stubs.Reflection.V2.Data.fsti(34,4-34,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.vconst)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_C_Reify @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_C_Reify @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_C_Reify))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_C_Reify))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_C_String; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12); use=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.vconst)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_C_String @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_C_String @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_C_String))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_C_String))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_C_True; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(30,4-30,10); use=FStar.Stubs.Reflection.V2.Data.fsti(30,4-30,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.vconst)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_C_True @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_C_True @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_C_True))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_C_True))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_C_Unit; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(28,4-28,10); use=FStar.Stubs.Reflection.V2.Data.fsti(28,4-28,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.vconst)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_C_Unit @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_C_Unit @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_C_Unit))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_C_Unit))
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
; free var typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named typing_Prims.string))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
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
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.C_False@tok FStar.Stubs.Reflection.V2.Data.vconst)
  :named typing_tok_FStar.Stubs.Reflection.V2.Data.C_False@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.C_Reify@tok FStar.Stubs.Reflection.V2.Data.vconst)
  :named typing_tok_FStar.Stubs.Reflection.V2.Data.C_Reify@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.C_True@tok FStar.Stubs.Reflection.V2.Data.vconst)
  :named typing_tok_FStar.Stubs.Reflection.V2.Data.C_True@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.C_Unit@tok FStar.Stubs.Reflection.V2.Data.vconst)
  :named typing_tok_FStar.Stubs.Reflection.V2.Data.C_Unit@tok))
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
; Encoding query formula : forall (c1: FStar.Stubs.Reflection.V2.Data.vconst) (c2: FStar.Stubs.Reflection.V2.Data.vconst).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post FStar.Order.order).
;     (forall (x: FStar.Order.order). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(C_Unit? (c1, c2)._1 && C_Unit? (c1, c2)._2) /\ ~(C_Int? (c1, c2)._1 && C_Int? (c1, c2)._2) /\
;     ~(C_True? (c1, c2)._1 && C_True? (c1, c2)._2) /\ ~(C_False? (c1, c2)._1 && C_False? (c1, c2)._2) /\
;     ~(C_String? (c1, c2)._1 && C_String? (c1, c2)._2) /\
;     ~(C_Range? (c1, c2)._1 && C_Range? (c1, c2)._2) /\
;     ~(C_Reify? (c1, c2)._1 && C_Reify? (c1, c2)._2) /\
;     ~(C_Reflect? (c1, c2)._1 && C_Reflect? (c1, c2)._2) /\
;     ~(C_Real? (c1, c2)._1 && C_Real? (c1, c2)._2) /\ ~(C_Char? (c1, c2)._1 && C_Char? (c1, c2)._2) /\
;     ~(C_Unit? (c1, c2)._1) /\ ~(C_Unit? (c1, c2)._2) /\ ~(C_Int? (c1, c2)._1) /\
;     ~(C_Int? (c1, c2)._2) /\ ~(C_True? (c1, c2)._1) /\ ~(C_True? (c1, c2)._2) /\
;     ~(C_False? (c1, c2)._1) /\ ~(C_False? (c1, c2)._2) /\ ~(C_String? (c1, c2)._1) /\
;     ~(C_String? (c1, c2)._2) /\ ~(C_Range? (c1, c2)._1) /\ ~(C_Range? (c1, c2)._2) /\
;     ~(C_Reify? (c1, c2)._1) /\ ~(C_Reify? (c1, c2)._2) /\ ~(C_Reflect? (c1, c2)._1) /\
;     ~(C_Reflect? (c1, c2)._2) /\ ~(C_Real? (c1, c2)._1) /\ ~(C_Real? (c1, c2)._2) /\
;     ~(C_Char? (c1, c2)._1) /\ ~(C_Char? (c1, c2)._2) ==>
;     Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let compare_const’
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
       (HasType @x0 FStar.Stubs.Reflection.V2.Data.vconst)
       (HasType @x1 FStar.Stubs.Reflection.V2.Data.vconst))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.Order.order))
          ;; def=Prims.fst(368,29-368,90); use=FStar.Reflection.V2.Compare.fst(35,4-56,49)
          (forall ((@x3 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.Reflection.V2.Compare.fst(35,4-56,49)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.Reflection.V2.Compare.fst(35,4-56,49)
             (ApplyTT @x2 @x3))
            :pattern ((ApplyTT @x2 @x3))
            :qid @query.2))
          ;; def=FStar.Reflection.V2.Compare.fst(36,6-36,20); use=FStar.Reflection.V2.Compare.fst(36,6-36,20)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(36,6-36,20); use=FStar.Reflection.V2.Compare.fst(36,6-36,20)
           (and
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_C_Unit
              (FStar.Pervasives.Native.__proj__Mktuple2__item___1
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.vconst
                FStar.Stubs.Reflection.V2.Data.vconst
                @x0
                @x1))))
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_C_Unit
              (FStar.Pervasives.Native.__proj__Mktuple2__item___2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.vconst
                FStar.Stubs.Reflection.V2.Data.vconst
                @x0
                @x1))))))
          ;; def=FStar.Reflection.V2.Compare.fst(37,6-37,22); use=FStar.Reflection.V2.Compare.fst(37,6-37,22)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(37,6-37,22); use=FStar.Reflection.V2.Compare.fst(37,6-37,22)
           (and
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_C_Int
              (FStar.Pervasives.Native.__proj__Mktuple2__item___1
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.vconst
                FStar.Stubs.Reflection.V2.Data.vconst
                @x0
                @x1))))
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_C_Int
              (FStar.Pervasives.Native.__proj__Mktuple2__item___2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.vconst
                FStar.Stubs.Reflection.V2.Data.vconst
                @x0
                @x1))))))
          ;; def=FStar.Reflection.V2.Compare.fst(38,6-38,20); use=FStar.Reflection.V2.Compare.fst(38,6-38,20)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(38,6-38,20); use=FStar.Reflection.V2.Compare.fst(38,6-38,20)
           (and
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_C_True
              (FStar.Pervasives.Native.__proj__Mktuple2__item___1
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.vconst
                FStar.Stubs.Reflection.V2.Data.vconst
                @x0
                @x1))))
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_C_True
              (FStar.Pervasives.Native.__proj__Mktuple2__item___2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.vconst
                FStar.Stubs.Reflection.V2.Data.vconst
                @x0
                @x1))))))
          ;; def=FStar.Reflection.V2.Compare.fst(39,6-39,22); use=FStar.Reflection.V2.Compare.fst(39,6-39,22)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(39,6-39,22); use=FStar.Reflection.V2.Compare.fst(39,6-39,22)
           (and
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_C_False
              (FStar.Pervasives.Native.__proj__Mktuple2__item___1
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.vconst
                FStar.Stubs.Reflection.V2.Data.vconst
                @x0
                @x1))))
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_C_False
              (FStar.Pervasives.Native.__proj__Mktuple2__item___2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.vconst
                FStar.Stubs.Reflection.V2.Data.vconst
                @x0
                @x1))))))
          ;; def=FStar.Reflection.V2.Compare.fst(40,6-40,30); use=FStar.Reflection.V2.Compare.fst(40,6-40,30)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(40,6-40,30); use=FStar.Reflection.V2.Compare.fst(40,6-40,30)
           (and
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_C_String
              (FStar.Pervasives.Native.__proj__Mktuple2__item___1
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.vconst
                FStar.Stubs.Reflection.V2.Data.vconst
                @x0
                @x1))))
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_C_String
              (FStar.Pervasives.Native.__proj__Mktuple2__item___2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.vconst
                FStar.Stubs.Reflection.V2.Data.vconst
                @x0
                @x1))))))
          ;; def=FStar.Reflection.V2.Compare.fst(41,6-41,28); use=FStar.Reflection.V2.Compare.fst(41,6-41,28)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(41,6-41,28); use=FStar.Reflection.V2.Compare.fst(41,6-41,28)
           (and
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_C_Range
              (FStar.Pervasives.Native.__proj__Mktuple2__item___1
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.vconst
                FStar.Stubs.Reflection.V2.Data.vconst
                @x0
                @x1))))
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_C_Range
              (FStar.Pervasives.Native.__proj__Mktuple2__item___2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.vconst
                FStar.Stubs.Reflection.V2.Data.vconst
                @x0
                @x1))))))
          ;; def=FStar.Reflection.V2.Compare.fst(42,6-42,22); use=FStar.Reflection.V2.Compare.fst(42,6-42,22)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(42,6-42,22); use=FStar.Reflection.V2.Compare.fst(42,6-42,22)
           (and
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_C_Reify
              (FStar.Pervasives.Native.__proj__Mktuple2__item___1
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.vconst
                FStar.Stubs.Reflection.V2.Data.vconst
                @x0
                @x1))))
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_C_Reify
              (FStar.Pervasives.Native.__proj__Mktuple2__item___2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.vconst
                FStar.Stubs.Reflection.V2.Data.vconst
                @x0
                @x1))))))
          ;; def=FStar.Reflection.V2.Compare.fst(43,6-43,32); use=FStar.Reflection.V2.Compare.fst(43,6-43,32)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(43,6-43,32); use=FStar.Reflection.V2.Compare.fst(43,6-43,32)
           (and
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_C_Reflect
              (FStar.Pervasives.Native.__proj__Mktuple2__item___1
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.vconst
                FStar.Stubs.Reflection.V2.Data.vconst
                @x0
                @x1))))
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_C_Reflect
              (FStar.Pervasives.Native.__proj__Mktuple2__item___2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.vconst
                FStar.Stubs.Reflection.V2.Data.vconst
                @x0
                @x1))))))
          ;; def=FStar.Reflection.V2.Compare.fst(44,6-44,26); use=FStar.Reflection.V2.Compare.fst(44,6-44,26)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(44,6-44,26); use=FStar.Reflection.V2.Compare.fst(44,6-44,26)
           (and
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_C_Real
              (FStar.Pervasives.Native.__proj__Mktuple2__item___1
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.vconst
                FStar.Stubs.Reflection.V2.Data.vconst
                @x0
                @x1))))
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_C_Real
              (FStar.Pervasives.Native.__proj__Mktuple2__item___2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.vconst
                FStar.Stubs.Reflection.V2.Data.vconst
                @x0
                @x1))))))
          ;; def=FStar.Reflection.V2.Compare.fst(45,6-45,26); use=FStar.Reflection.V2.Compare.fst(45,6-45,26)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(45,6-45,26); use=FStar.Reflection.V2.Compare.fst(45,6-45,26)
           (and
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_C_Char
              (FStar.Pervasives.Native.__proj__Mktuple2__item___1
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.vconst
                FStar.Stubs.Reflection.V2.Data.vconst
                @x0
                @x1))))
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_C_Char
              (FStar.Pervasives.Native.__proj__Mktuple2__item___2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.vconst
                FStar.Stubs.Reflection.V2.Data.vconst
                @x0
                @x1))))))
          ;; def=FStar.Reflection.V2.Compare.fst(47,6-47,16); use=FStar.Reflection.V2.Compare.fst(47,6-47,16)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(47,6-47,16); use=FStar.Reflection.V2.Compare.fst(47,6-47,16)
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_C_Unit
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.vconst
              FStar.Stubs.Reflection.V2.Data.vconst
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               @x0
               @x1)))))
          ;; def=FStar.Reflection.V2.Compare.fst(47,31-47,40); use=FStar.Reflection.V2.Compare.fst(47,31-47,40)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(47,31-47,40); use=FStar.Reflection.V2.Compare.fst(47,31-47,40)
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_C_Unit
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.vconst
              FStar.Stubs.Reflection.V2.Data.vconst
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               @x0
               @x1)))))
          ;; def=FStar.Reflection.V2.Compare.fst(48,6-48,16); use=FStar.Reflection.V2.Compare.fst(48,6-48,16)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(48,6-48,16); use=FStar.Reflection.V2.Compare.fst(48,6-48,16)
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_C_Int
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.vconst
              FStar.Stubs.Reflection.V2.Data.vconst
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               @x0
               @x1)))))
          ;; def=FStar.Reflection.V2.Compare.fst(48,31-48,41); use=FStar.Reflection.V2.Compare.fst(48,31-48,41)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(48,31-48,41); use=FStar.Reflection.V2.Compare.fst(48,31-48,41)
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_C_Int
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.vconst
              FStar.Stubs.Reflection.V2.Data.vconst
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               @x0
               @x1)))))
          ;; def=FStar.Reflection.V2.Compare.fst(49,6-49,16); use=FStar.Reflection.V2.Compare.fst(49,6-49,16)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(49,6-49,16); use=FStar.Reflection.V2.Compare.fst(49,6-49,16)
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_C_True
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.vconst
              FStar.Stubs.Reflection.V2.Data.vconst
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               @x0
               @x1)))))
          ;; def=FStar.Reflection.V2.Compare.fst(49,31-49,40); use=FStar.Reflection.V2.Compare.fst(49,31-49,40)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(49,31-49,40); use=FStar.Reflection.V2.Compare.fst(49,31-49,40)
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_C_True
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.vconst
              FStar.Stubs.Reflection.V2.Data.vconst
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               @x0
               @x1)))))
          ;; def=FStar.Reflection.V2.Compare.fst(50,6-50,16); use=FStar.Reflection.V2.Compare.fst(50,6-50,16)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(50,6-50,16); use=FStar.Reflection.V2.Compare.fst(50,6-50,16)
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_C_False
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.vconst
              FStar.Stubs.Reflection.V2.Data.vconst
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               @x0
               @x1)))))
          ;; def=FStar.Reflection.V2.Compare.fst(50,31-50,41); use=FStar.Reflection.V2.Compare.fst(50,31-50,41)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(50,31-50,41); use=FStar.Reflection.V2.Compare.fst(50,31-50,41)
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_C_False
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.vconst
              FStar.Stubs.Reflection.V2.Data.vconst
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               @x0
               @x1)))))
          ;; def=FStar.Reflection.V2.Compare.fst(51,6-51,19); use=FStar.Reflection.V2.Compare.fst(51,6-51,19)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(51,6-51,19); use=FStar.Reflection.V2.Compare.fst(51,6-51,19)
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_C_String
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.vconst
              FStar.Stubs.Reflection.V2.Data.vconst
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               @x0
               @x1)))))
          ;; def=FStar.Reflection.V2.Compare.fst(51,31-51,44); use=FStar.Reflection.V2.Compare.fst(51,31-51,44)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(51,31-51,44); use=FStar.Reflection.V2.Compare.fst(51,31-51,44)
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_C_String
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.vconst
              FStar.Stubs.Reflection.V2.Data.vconst
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               @x0
               @x1)))))
          ;; def=FStar.Reflection.V2.Compare.fst(52,6-52,18); use=FStar.Reflection.V2.Compare.fst(52,6-52,18)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(52,6-52,18); use=FStar.Reflection.V2.Compare.fst(52,6-52,18)
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_C_Range
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.vconst
              FStar.Stubs.Reflection.V2.Data.vconst
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               @x0
               @x1)))))
          ;; def=FStar.Reflection.V2.Compare.fst(52,31-52,43); use=FStar.Reflection.V2.Compare.fst(52,31-52,43)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(52,31-52,43); use=FStar.Reflection.V2.Compare.fst(52,31-52,43)
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_C_Range
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.vconst
              FStar.Stubs.Reflection.V2.Data.vconst
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               @x0
               @x1)))))
          ;; def=FStar.Reflection.V2.Compare.fst(53,6-53,16); use=FStar.Reflection.V2.Compare.fst(53,6-53,16)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(53,6-53,16); use=FStar.Reflection.V2.Compare.fst(53,6-53,16)
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_C_Reify
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.vconst
              FStar.Stubs.Reflection.V2.Data.vconst
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               @x0
               @x1)))))
          ;; def=FStar.Reflection.V2.Compare.fst(53,31-53,41); use=FStar.Reflection.V2.Compare.fst(53,31-53,41)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(53,31-53,41); use=FStar.Reflection.V2.Compare.fst(53,31-53,41)
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_C_Reify
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.vconst
              FStar.Stubs.Reflection.V2.Data.vconst
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               @x0
               @x1)))))
          ;; def=FStar.Reflection.V2.Compare.fst(54,6-54,20); use=FStar.Reflection.V2.Compare.fst(54,6-54,20)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(54,6-54,20); use=FStar.Reflection.V2.Compare.fst(54,6-54,20)
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_C_Reflect
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.vconst
              FStar.Stubs.Reflection.V2.Data.vconst
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               @x0
               @x1)))))
          ;; def=FStar.Reflection.V2.Compare.fst(54,31-54,45); use=FStar.Reflection.V2.Compare.fst(54,31-54,45)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(54,31-54,45); use=FStar.Reflection.V2.Compare.fst(54,31-54,45)
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_C_Reflect
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.vconst
              FStar.Stubs.Reflection.V2.Data.vconst
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               @x0
               @x1)))))
          ;; def=FStar.Reflection.V2.Compare.fst(55,6-55,17); use=FStar.Reflection.V2.Compare.fst(55,6-55,17)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(55,6-55,17); use=FStar.Reflection.V2.Compare.fst(55,6-55,17)
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_C_Real
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.vconst
              FStar.Stubs.Reflection.V2.Data.vconst
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               @x0
               @x1)))))
          ;; def=FStar.Reflection.V2.Compare.fst(55,31-55,43); use=FStar.Reflection.V2.Compare.fst(55,31-55,43)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(55,31-55,43); use=FStar.Reflection.V2.Compare.fst(55,31-55,43)
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_C_Real
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.vconst
              FStar.Stubs.Reflection.V2.Data.vconst
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               @x0
               @x1)))))
          ;; def=FStar.Reflection.V2.Compare.fst(56,6-56,17); use=FStar.Reflection.V2.Compare.fst(56,6-56,17)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(56,6-56,17); use=FStar.Reflection.V2.Compare.fst(56,6-56,17)
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_C_Char
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.vconst
              FStar.Stubs.Reflection.V2.Data.vconst
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               @x0
               @x1)))))
          ;; def=FStar.Reflection.V2.Compare.fst(56,31-56,43); use=FStar.Reflection.V2.Compare.fst(56,31-56,43)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(56,31-56,43); use=FStar.Reflection.V2.Compare.fst(56,31-56,43)
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_C_Char
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.vconst
              FStar.Stubs.Reflection.V2.Data.vconst
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.vconst
               FStar.Stubs.Reflection.V2.Data.vconst
               @x0
               @x1))))))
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

; QUERY ID: (FStar.Reflection.V2.Compare.compare_const, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Stubs.Reflection.Types.ident () Term)
(declare-fun FStar.Stubs.Reflection.Types.univ_name () Term)
(declare-fun FStar.Stubs.Reflection.Types.universe () Term)
(declare-fun FStar.Stubs.Reflection.Types.universe_uvar () Term)
(declare-fun FStar.Stubs.Reflection.V2.Builtins.inspect_universe (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Uv_BVar (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Uv_BVar_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Uv_Max (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Uv_Max_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Uv_Name (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Uv_Name_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Uv_Succ (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Uv_Succ_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Uv_Unif (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Uv_Unif_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Uv_Unk () Term)
; data constructor proxy: FStar.Stubs.Reflection.V2.Data.Uv_Unk
(declare-fun FStar.Stubs.Reflection.V2.Data.Uv_Unk@tok () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Uv_Zero () Term)
; data constructor proxy: FStar.Stubs.Reflection.V2.Data.Uv_Zero
(declare-fun FStar.Stubs.Reflection.V2.Data.Uv_Zero@tok () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.universe_view () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.universes () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_Uv_BVar (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Max (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Name (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Succ (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unif (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unk (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Zero (Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_6113a8c9c63300a669d20d11809552e0 (Term) Term)
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Uv_BVar ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 366)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Uv_BVar (FStar.Stubs.Reflection.V2.Data.Uv_BVar_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Uv_Max ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 361)
  (= __@x0 (FStar.Stubs.Reflection.V2.Data.Uv_Max (FStar.Stubs.Reflection.V2.Data.Uv_Max_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Uv_Name ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 371)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Uv_Name (FStar.Stubs.Reflection.V2.Data.Uv_Name_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Uv_Succ ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 356)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Uv_Succ (FStar.Stubs.Reflection.V2.Data.Uv_Succ_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Uv_Unif ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 376)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Uv_Unif (FStar.Stubs.Reflection.V2.Data.Uv_Unif_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Uv_Unk ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 381) (= __@x0 FStar.Stubs.Reflection.V2.Data.Uv_Unk)))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Uv_Zero ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 354) (= __@x0 FStar.Stubs.Reflection.V2.Data.Uv_Zero)))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.ident; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 131 (Term_constr_id FStar.Stubs.Reflection.Types.ident))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.ident))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 137 (Term_constr_id FStar.Stubs.Reflection.Types.universe))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.universe))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe_uvar; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 134 (Term_constr_id FStar.Stubs.Reflection.Types.universe_uvar))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.universe_uvar))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(135,4-135,11); use=FStar.Stubs.Reflection.V2.Data.fsti(135,4-135,11)
  (forall ((@x0 Term))
   (! (= 366 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Uv_BVar @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Uv_BVar @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Uv_BVar))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Uv_BVar))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(134,4-134,10); use=FStar.Stubs.Reflection.V2.Data.fsti(134,4-134,10)
  (forall ((@x0 Term))
   (! (= 361 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Uv_Max @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Uv_Max @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Uv_Max))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Uv_Max))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(136,4-136,11); use=FStar.Stubs.Reflection.V2.Data.fsti(136,4-136,11)
  (forall ((@x0 Term))
   (! (= 371 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Uv_Name @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Uv_Name @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Uv_Name))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Uv_Name))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(133,4-133,11); use=FStar.Stubs.Reflection.V2.Data.fsti(133,4-133,11)
  (forall ((@x0 Term))
   (! (= 356 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Uv_Succ @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Uv_Succ @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Uv_Succ))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Uv_Succ))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(137,4-137,11); use=FStar.Stubs.Reflection.V2.Data.fsti(137,4-137,11)
  (forall ((@x0 Term))
   (! (= 376 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Uv_Unif @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Uv_Unif @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Uv_Unif))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Uv_Unif))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 381 (Term_constr_id FStar.Stubs.Reflection.V2.Data.Uv_Unk))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Uv_Unk))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 354 (Term_constr_id FStar.Stubs.Reflection.V2.Data.Uv_Zero))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Uv_Zero))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 348 (Term_constr_id FStar.Stubs.Reflection.V2.Data.universe_view))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.universe_view))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(135,4-135,11); use=FStar.Stubs.Reflection.V2.Data.fsti(135,4-135,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Uv_BVar @x1)
      FStar.Stubs.Reflection.V2.Data.universe_view)
     (HasTypeFuel @u0 @x1 Prims.nat))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Uv_BVar @x1)
       FStar.Stubs.Reflection.V2.Data.universe_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Uv_BVar))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Uv_BVar))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(134,4-134,10); use=FStar.Stubs.Reflection.V2.Data.fsti(134,4-134,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Uv_Max @x1)
      FStar.Stubs.Reflection.V2.Data.universe_view)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.universes))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Uv_Max @x1)
       FStar.Stubs.Reflection.V2.Data.universe_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Uv_Max))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Uv_Max))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(136,4-136,11); use=FStar.Stubs.Reflection.V2.Data.fsti(136,4-136,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Uv_Name @x1)
      FStar.Stubs.Reflection.V2.Data.universe_view)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.univ_name))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Uv_Name @x1)
       FStar.Stubs.Reflection.V2.Data.universe_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Uv_Name))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Uv_Name))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(133,4-133,11); use=FStar.Stubs.Reflection.V2.Data.fsti(133,4-133,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Uv_Succ @x1)
      FStar.Stubs.Reflection.V2.Data.universe_view)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.universe))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Uv_Succ @x1)
       FStar.Stubs.Reflection.V2.Data.universe_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Uv_Succ))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Uv_Succ))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(137,4-137,11); use=FStar.Stubs.Reflection.V2.Data.fsti(137,4-137,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Uv_Unif @x1)
      FStar.Stubs.Reflection.V2.Data.universe_view)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.universe_uvar))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Uv_Unif @x1)
       FStar.Stubs.Reflection.V2.Data.universe_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Uv_Unif))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Uv_Unif))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(135,4-135,11); use=FStar.Stubs.Reflection.V2.Data.fsti(135,4-135,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Prims.nat)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Uv_BVar @x1)
      FStar.Stubs.Reflection.V2.Data.universe_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Uv_BVar @x1)
       FStar.Stubs.Reflection.V2.Data.universe_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Uv_BVar@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Uv_BVar@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(134,4-134,10); use=FStar.Stubs.Reflection.V2.Data.fsti(134,4-134,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.universes)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Uv_Max @x1)
      FStar.Stubs.Reflection.V2.Data.universe_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Uv_Max @x1)
       FStar.Stubs.Reflection.V2.Data.universe_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Uv_Max@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Uv_Max@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(136,4-136,11); use=FStar.Stubs.Reflection.V2.Data.fsti(136,4-136,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.univ_name)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Uv_Name @x1)
      FStar.Stubs.Reflection.V2.Data.universe_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Uv_Name @x1)
       FStar.Stubs.Reflection.V2.Data.universe_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Uv_Name@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Uv_Name@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(133,4-133,11); use=FStar.Stubs.Reflection.V2.Data.fsti(133,4-133,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.universe)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Uv_Succ @x1)
      FStar.Stubs.Reflection.V2.Data.universe_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Uv_Succ @x1)
       FStar.Stubs.Reflection.V2.Data.universe_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Uv_Succ@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Uv_Succ@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(137,4-137,11); use=FStar.Stubs.Reflection.V2.Data.fsti(137,4-137,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.universe_uvar)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Uv_Unif @x1)
      FStar.Stubs.Reflection.V2.Data.universe_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Uv_Unif @x1)
       FStar.Stubs.Reflection.V2.Data.universe_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Uv_Unif@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Uv_Unif@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(138,4-138,10); use=FStar.Stubs.Reflection.V2.Data.fsti(138,4-138,10)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel
     @u0
     FStar.Stubs.Reflection.V2.Data.Uv_Unk
     FStar.Stubs.Reflection.V2.Data.universe_view)
    :pattern
     ((HasTypeFuel
       @u0
       FStar.Stubs.Reflection.V2.Data.Uv_Unk
       FStar.Stubs.Reflection.V2.Data.universe_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Uv_Unk@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Uv_Unk@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(132,4-132,11); use=FStar.Stubs.Reflection.V2.Data.fsti(132,4-132,11)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel
     @u0
     FStar.Stubs.Reflection.V2.Data.Uv_Zero
     FStar.Stubs.Reflection.V2.Data.universe_view)
    :pattern
     ((HasTypeFuel
       @u0
       FStar.Stubs.Reflection.V2.Data.Uv_Zero
       FStar.Stubs.Reflection.V2.Data.universe_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Uv_Zero@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Uv_Zero@tok))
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
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(135,4-135,11); use=FStar.Stubs.Reflection.V2.Data.fsti(135,4-135,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_BVar @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.Uv_BVar @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Uv_BVar @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.Uv_BVar))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.Uv_BVar))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(134,4-134,10); use=FStar.Stubs.Reflection.V2.Data.fsti(134,4-134,10)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Max @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.Uv_Max @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Max @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.Uv_Max))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.Uv_Max))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(136,4-136,11); use=FStar.Stubs.Reflection.V2.Data.fsti(136,4-136,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Name @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.Uv_Name @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Name @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.Uv_Name))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.Uv_Name))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(133,4-133,11); use=FStar.Stubs.Reflection.V2.Data.fsti(133,4-133,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Succ @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.Uv_Succ @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Succ @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.Uv_Succ))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.Uv_Succ))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(137,4-137,11); use=FStar.Stubs.Reflection.V2.Data.fsti(137,4-137,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unif @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.Uv_Unif @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unif @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.Uv_Unif))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.Uv_Unif))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(138,4-138,10); use=FStar.Stubs.Reflection.V2.Data.fsti(138,4-138,10)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unk @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.Uv_Unk @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unk @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.Uv_Unk))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.Uv_Unk))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(132,4-132,11); use=FStar.Stubs.Reflection.V2.Data.fsti(132,4-132,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Zero @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.Uv_Zero @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Zero @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.Uv_Zero))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.Uv_Zero))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; equality for proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.Uv_Unk@tok FStar.Stubs.Reflection.V2.Data.Uv_Unk)
  :named equality_tok_FStar.Stubs.Reflection.V2.Data.Uv_Unk@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.Uv_Zero@tok FStar.Stubs.Reflection.V2.Data.Uv_Zero)
  :named equality_tok_FStar.Stubs.Reflection.V2.Data.Uv_Zero@tok))
; Equation for FStar.Stubs.Reflection.Types.univ_name
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.univ_name; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= FStar.Stubs.Reflection.Types.univ_name FStar.Stubs.Reflection.Types.ident)
  :named equation_FStar.Stubs.Reflection.Types.univ_name))
; Equation for FStar.Stubs.Reflection.V2.Data.universes
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universes; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (=
   FStar.Stubs.Reflection.V2.Data.universes
   (Prims.list U_zero FStar.Stubs.Reflection.Types.universe))
  :named equation_FStar.Stubs.Reflection.V2.Data.universes))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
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
; inversion axiom
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(131,5-131,18); use=FStar.Stubs.Reflection.V2.Data.fsti(131,5-131,18)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Stubs.Reflection.V2.Data.universe_view)
     (or
      (is-FStar.Stubs.Reflection.V2.Data.Uv_Zero @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Uv_Succ @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Uv_Max @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Uv_BVar @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Uv_Name @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Uv_Unif @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Uv_Unk @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Stubs.Reflection.V2.Data.universe_view))
    :qid fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.universe_view))
  :named fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.universe_view))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.ident; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.ident (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.ident))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.univ_name; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.univ_name (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.univ_name))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.universe (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.universe))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe_uvar; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.universe_uvar (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.universe_uvar))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universes; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.universes (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.V2.Data.universes))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_6113a8c9c63300a669d20d11809552e0
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.inspect_universe; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(73,37-73,62); use=FStar.Stubs.Reflection.V2.Builtins.fsti(73,37-73,62)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6113a8c9c63300a669d20d11809552e0 @x0)))
     (Valid (Prims.hasEq U_zero FStar.Stubs.Reflection.V2.Data.universe_view)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6113a8c9c63300a669d20d11809552e0 @x0))))
    :qid haseqTm_refine_6113a8c9c63300a669d20d11809552e0))
  :named haseqTm_refine_6113a8c9c63300a669d20d11809552e0))
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.universe_view (Tm_type U_zero))
  :named kinding_FStar.Stubs.Reflection.V2.Data.universe_view@tok))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(135,4-135,11); use=FStar.Stubs.Reflection.V2.Data.fsti(135,4-135,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Uv_BVar_@_0 (FStar.Stubs.Reflection.V2.Data.Uv_BVar @x0))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Uv_BVar @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Uv_BVar_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Uv_BVar_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(134,4-134,10); use=FStar.Stubs.Reflection.V2.Data.fsti(134,4-134,10)
  (forall ((@x0 Term))
   (! (= (FStar.Stubs.Reflection.V2.Data.Uv_Max_@_0 (FStar.Stubs.Reflection.V2.Data.Uv_Max @x0)) @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Uv_Max @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Uv_Max_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Uv_Max_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(136,4-136,11); use=FStar.Stubs.Reflection.V2.Data.fsti(136,4-136,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Uv_Name_@_0 (FStar.Stubs.Reflection.V2.Data.Uv_Name @x0))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Uv_Name @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Uv_Name_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Uv_Name_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(133,4-133,11); use=FStar.Stubs.Reflection.V2.Data.fsti(133,4-133,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Uv_Succ_@_0 (FStar.Stubs.Reflection.V2.Data.Uv_Succ @x0))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Uv_Succ @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Uv_Succ_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Uv_Succ_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(137,4-137,11); use=FStar.Stubs.Reflection.V2.Data.fsti(137,4-137,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Uv_Unif_@_0 (FStar.Stubs.Reflection.V2.Data.Uv_Unif @x0))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Uv_Unif @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Uv_Unif_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Uv_Unif_@_0))
; refinement_interpretation
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! ;; def=Prims.fst(642,11-642,25); use=Prims.fst(642,11-642,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_542f9d4f129664613f2483a6c88bc7c2)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
      (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
    :qid refinement_interpretation_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
  :named refinement_interpretation_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement_interpretation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.inspect_universe; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(73,37-73,62); use=FStar.Stubs.Reflection.V2.Builtins.fsti(73,37-73,62)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6113a8c9c63300a669d20d11809552e0 @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.universe_view)
      ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(73,54-73,61); use=FStar.Stubs.Reflection.V2.Builtins.fsti(73,54-73,61)
      (Valid
       ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(73,54-73,61); use=FStar.Stubs.Reflection.V2.Builtins.fsti(73,54-73,61)
       (Prims.precedes
        U_zero
        U_zero
        FStar.Stubs.Reflection.V2.Data.universe_view
        FStar.Stubs.Reflection.Types.universe
        @x1
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6113a8c9c63300a669d20d11809552e0 @x2)))
    :qid refinement_interpretation_Tm_refine_6113a8c9c63300a669d20d11809552e0))
  :named refinement_interpretation_Tm_refine_6113a8c9c63300a669d20d11809552e0))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.inspect_universe; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(73,37-73,62); use=FStar.Stubs.Reflection.V2.Builtins.fsti(73,37-73,62)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_6113a8c9c63300a669d20d11809552e0 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6113a8c9c63300a669d20d11809552e0 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6113a8c9c63300a669d20d11809552e0))
  :named refinement_kinding_Tm_refine_6113a8c9c63300a669d20d11809552e0))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(135,4-135,11); use=FStar.Stubs.Reflection.V2.Data.fsti(135,4-135,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Uv_BVar @x1)
      FStar.Stubs.Reflection.V2.Data.universe_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.Uv_BVar @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Uv_BVar @x1)
       FStar.Stubs.Reflection.V2.Data.universe_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Uv_BVar))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Uv_BVar))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(134,4-134,10); use=FStar.Stubs.Reflection.V2.Data.fsti(134,4-134,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Uv_Max @x1)
      FStar.Stubs.Reflection.V2.Data.universe_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.Uv_Max @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Uv_Max @x1)
       FStar.Stubs.Reflection.V2.Data.universe_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Uv_Max))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Uv_Max))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(136,4-136,11); use=FStar.Stubs.Reflection.V2.Data.fsti(136,4-136,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Uv_Name @x1)
      FStar.Stubs.Reflection.V2.Data.universe_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.Uv_Name @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Uv_Name @x1)
       FStar.Stubs.Reflection.V2.Data.universe_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Uv_Name))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Uv_Name))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(133,4-133,11); use=FStar.Stubs.Reflection.V2.Data.fsti(133,4-133,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Uv_Succ @x1)
      FStar.Stubs.Reflection.V2.Data.universe_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.Uv_Succ @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Uv_Succ @x1)
       FStar.Stubs.Reflection.V2.Data.universe_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Uv_Succ))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Uv_Succ))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(137,4-137,11); use=FStar.Stubs.Reflection.V2.Data.fsti(137,4-137,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Uv_Unif @x1)
      FStar.Stubs.Reflection.V2.Data.universe_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.Uv_Unif @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Uv_Unif @x1)
       FStar.Stubs.Reflection.V2.Data.universe_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Uv_Unif))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Uv_Unif))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.ident; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.ident (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.ident))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.univ_name; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.univ_name (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.univ_name))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.universe (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.universe))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe_uvar; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.universe_uvar (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.universe_uvar))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.inspect_universe; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(73,4-73,20); use=FStar.Stubs.Reflection.V2.Builtins.fsti(73,4-73,20)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.Types.universe)
     (HasType
      (FStar.Stubs.Reflection.V2.Builtins.inspect_universe @x0)
      (Tm_refine_6113a8c9c63300a669d20d11809552e0 @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Builtins.inspect_universe @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Builtins.inspect_universe))
  :named typing_FStar.Stubs.Reflection.V2.Builtins.inspect_universe))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universes; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.universes (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.V2.Data.universes))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(135,4-135,11); use=FStar.Stubs.Reflection.V2.Data.fsti(135,4-135,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.universe_view)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_BVar @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Uv_BVar @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_Uv_BVar))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_Uv_BVar))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(134,4-134,10); use=FStar.Stubs.Reflection.V2.Data.fsti(134,4-134,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.universe_view)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Max @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Max @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Max))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Max))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(136,4-136,11); use=FStar.Stubs.Reflection.V2.Data.fsti(136,4-136,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.universe_view)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Name @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Name @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Name))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Name))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(133,4-133,11); use=FStar.Stubs.Reflection.V2.Data.fsti(133,4-133,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.universe_view)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Succ @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Succ @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Succ))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Succ))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(137,4-137,11); use=FStar.Stubs.Reflection.V2.Data.fsti(137,4-137,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.universe_view)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unif @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unif @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unif))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unif))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(138,4-138,10); use=FStar.Stubs.Reflection.V2.Data.fsti(138,4-138,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.universe_view)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unk @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unk @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unk))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unk))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(132,4-132,11); use=FStar.Stubs.Reflection.V2.Data.fsti(132,4-132,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.universe_view)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Zero @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Zero @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Zero))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Zero))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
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
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.Uv_Unk@tok FStar.Stubs.Reflection.V2.Data.universe_view)
  :named typing_tok_FStar.Stubs.Reflection.V2.Data.Uv_Unk@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universe_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Zero; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Succ; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Max; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Name; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unif; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Uv_Unk; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.Uv_Zero@tok FStar.Stubs.Reflection.V2.Data.universe_view)
  :named typing_tok_FStar.Stubs.Reflection.V2.Data.Uv_Zero@tok))
(push) ;; push{1
; u1 : FStar.Stubs.Reflection.Types.universe (FStar.Stubs.Reflection.Types.universe)
(declare-fun x_1e7d50258c90a67cd2d1434776b23416_0 () Term)
; binder_x_1e7d50258c90a67cd2d1434776b23416_0
;;; Fact-ids: 
(assert
 (! (HasType x_1e7d50258c90a67cd2d1434776b23416_0 FStar.Stubs.Reflection.Types.universe)
  :named binder_x_1e7d50258c90a67cd2d1434776b23416_0))
; u2 : FStar.Stubs.Reflection.Types.universe (FStar.Stubs.Reflection.Types.universe)
(declare-fun x_1e7d50258c90a67cd2d1434776b23416_1 () Term)
; binder_x_1e7d50258c90a67cd2d1434776b23416_1
;;; Fact-ids: 
(assert
 (! (HasType x_1e7d50258c90a67cd2d1434776b23416_1 FStar.Stubs.Reflection.Types.universe)
  :named binder_x_1e7d50258c90a67cd2d1434776b23416_1))
(declare-fun Tm_refine_1a27e358e0c2fe2db59a71bae5a66dbb (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.V2.Compare.fst(63,26-79,19); use=FStar.Reflection.V2.Compare.fst(63,26-79,19)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_1a27e358e0c2fe2db59a71bae5a66dbb @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1a27e358e0c2fe2db59a71bae5a66dbb @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1a27e358e0c2fe2db59a71bae5a66dbb))
  :named refinement_kinding_Tm_refine_1a27e358e0c2fe2db59a71bae5a66dbb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.V2.Compare.fst(63,26-79,19); use=FStar.Reflection.V2.Compare.fst(63,26-79,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1a27e358e0c2fe2db59a71bae5a66dbb @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.universe)
      ;; def=FStar.Reflection.V2.Compare.fst(63,26-79,19); use=FStar.Reflection.V2.Compare.fst(63,26-79,19)
      ;; def=FStar.Reflection.V2.Compare.fst(63,26-79,19); use=FStar.Reflection.V2.Compare.fst(63,26-79,19)
      (or
       ;; def=FStar.Reflection.V2.Compare.fst(64,2-79,19); use=FStar.Reflection.V2.Compare.fst(64,2-79,19)
       (Valid
        ;; def=FStar.Reflection.V2.Compare.fst(64,2-79,19); use=FStar.Reflection.V2.Compare.fst(64,2-79,19)
        (Prims.precedes
         U_zero
         U_zero
         FStar.Stubs.Reflection.Types.universe
         FStar.Stubs.Reflection.Types.universe
         @x2
         x_1e7d50258c90a67cd2d1434776b23416_0))
       ;; def=FStar.Reflection.V2.Compare.fst(63,26-79,19); use=FStar.Reflection.V2.Compare.fst(63,26-79,19)
       (and
        ;; def=FStar.Reflection.V2.Compare.fst(63,26-63,28); use=FStar.Reflection.V2.Compare.fst(63,26-63,28)
        (Valid
         ;; def=FStar.Reflection.V2.Compare.fst(63,26-63,28); use=FStar.Reflection.V2.Compare.fst(63,26-63,28)
         (Prims.op_Equals_Equals_Equals
          U_zero
          FStar.Stubs.Reflection.Types.universe
          FStar.Stubs.Reflection.Types.universe
          @x2
          x_1e7d50258c90a67cd2d1434776b23416_0))
        ;; def=FStar.Reflection.V2.Compare.fst(64,2-79,19); use=FStar.Reflection.V2.Compare.fst(64,2-79,19)
        (Valid
         ;; def=FStar.Reflection.V2.Compare.fst(64,2-79,19); use=FStar.Reflection.V2.Compare.fst(64,2-79,19)
         (Prims.precedes
          U_zero
          U_zero
          FStar.Stubs.Reflection.Types.universe
          FStar.Stubs.Reflection.Types.universe
          @x1
          x_1e7d50258c90a67cd2d1434776b23416_1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1a27e358e0c2fe2db59a71bae5a66dbb @x2)))
    :qid refinement_interpretation_Tm_refine_1a27e358e0c2fe2db59a71bae5a66dbb))
  :named refinement_interpretation_Tm_refine_1a27e358e0c2fe2db59a71bae5a66dbb))
; haseq for Tm_refine_1a27e358e0c2fe2db59a71bae5a66dbb
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.V2.Compare.fst(63,26-79,19); use=FStar.Reflection.V2.Compare.fst(63,26-79,19)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1a27e358e0c2fe2db59a71bae5a66dbb @x0)))
     (Valid (Prims.hasEq U_zero FStar.Stubs.Reflection.Types.universe)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1a27e358e0c2fe2db59a71bae5a66dbb @x0))))
    :qid haseqTm_refine_1a27e358e0c2fe2db59a71bae5a66dbb))
  :named haseqTm_refine_1a27e358e0c2fe2db59a71bae5a66dbb))
(declare-fun FStar.Reflection.V2.Compare.compare_universe (Term Term) Term)

; u1: universe -> u2: universe{u1 << u1 \/ u1 === u1 /\ u2 << u2} -> order
(declare-fun Tm_arrow_2bd97bcc22afb740cfc262c670204ea8 () Term)
; kinding_Tm_arrow_2bd97bcc22afb740cfc262c670204ea8
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_2bd97bcc22afb740cfc262c670204ea8 (Tm_type U_zero))
  :named kinding_Tm_arrow_2bd97bcc22afb740cfc262c670204ea8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.V2.Compare.fst(63,26-79,19); use=FStar.Reflection.V2.Compare.fst(63,8-79,19)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_2bd97bcc22afb740cfc262c670204ea8)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_2bd97bcc22afb740cfc262c670204ea8))
    :qid FStar.Reflection.V2.Compare_pre_typing_Tm_arrow_2bd97bcc22afb740cfc262c670204ea8))
  :named FStar.Reflection.V2.Compare_pre_typing_Tm_arrow_2bd97bcc22afb740cfc262c670204ea8))
; interpretation_Tm_arrow_2bd97bcc22afb740cfc262c670204ea8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.V2.Compare.fst(63,26-79,19); use=FStar.Reflection.V2.Compare.fst(63,8-79,19)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_2bd97bcc22afb740cfc262c670204ea8)
     (and
      ;; def=FStar.Reflection.V2.Compare.fst(63,26-79,19); use=FStar.Reflection.V2.Compare.fst(63,8-79,19)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 FStar.Stubs.Reflection.Types.universe)
          (HasType @x2 (Tm_refine_1a27e358e0c2fe2db59a71bae5a66dbb @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) FStar.Order.order))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.Reflection.V2.Compare_interpretation_Tm_arrow_2bd97bcc22afb740cfc262c670204ea8.1))
      (IsTotFun @x0)
      ;; def=FStar.Reflection.V2.Compare.fst(63,26-79,19); use=FStar.Reflection.V2.Compare.fst(63,8-79,19)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 FStar.Stubs.Reflection.Types.universe) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Reflection.V2.Compare_interpretation_Tm_arrow_2bd97bcc22afb740cfc262c670204ea8.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_2bd97bcc22afb740cfc262c670204ea8))
    :qid FStar.Reflection.V2.Compare_interpretation_Tm_arrow_2bd97bcc22afb740cfc262c670204ea8))
  :named FStar.Reflection.V2.Compare_interpretation_Tm_arrow_2bd97bcc22afb740cfc262c670204ea8))
(declare-fun FStar.Reflection.V2.Compare.compare_universe@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.V2.Compare.fst(63,8-63,24); use=FStar.Reflection.V2.Compare.fst(63,8-63,24)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT FStar.Reflection.V2.Compare.compare_universe@tok @x0) @x1)
     (FStar.Reflection.V2.Compare.compare_universe @x0 @x1))
    :pattern ((ApplyTT (ApplyTT FStar.Reflection.V2.Compare.compare_universe@tok @x0) @x1))
    :qid token_correspondence_FStar.Reflection.V2.Compare.compare_universe))
  :named token_correspondence_FStar.Reflection.V2.Compare.compare_universe))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.V2.Compare.fst(63,8-63,24); use=FStar.Reflection.V2.Compare.fst(63,8-63,24)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       FStar.Reflection.V2.Compare.compare_universe@tok
       Tm_arrow_2bd97bcc22afb740cfc262c670204ea8))
     ;; def=FStar.Reflection.V2.Compare.fst(63,8-63,24); use=FStar.Reflection.V2.Compare.fst(63,8-63,24)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT (ApplyTT FStar.Reflection.V2.Compare.compare_universe@tok @x1) @x2)
        (FStar.Reflection.V2.Compare.compare_universe @x1 @x2))
       :pattern ((FStar.Reflection.V2.Compare.compare_universe @x1 @x2))
       :qid function_token_typing_FStar.Reflection.V2.Compare.compare_universe.1)))
    :pattern ((ApplyTT @x0 FStar.Reflection.V2.Compare.compare_universe@tok))
    :qid function_token_typing_FStar.Reflection.V2.Compare.compare_universe))
  :named function_token_typing_FStar.Reflection.V2.Compare.compare_universe))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Reflection.V2.Compare.fst(63,8-63,24); use=FStar.Reflection.V2.Compare.fst(63,8-63,24)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 FStar.Stubs.Reflection.Types.universe)
      (HasType @x1 (Tm_refine_1a27e358e0c2fe2db59a71bae5a66dbb @x0)))
     (HasType (FStar.Reflection.V2.Compare.compare_universe @x0 @x1) FStar.Order.order))
    :pattern ((FStar.Reflection.V2.Compare.compare_universe @x0 @x1))
    :qid typing_FStar.Reflection.V2.Compare.compare_universe))
  :named typing_FStar.Reflection.V2.Compare.compare_universe))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_038f66433b4dfbc7f814304ee1017244 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(72,6-72,18); use=FStar.Reflection.V2.Compare.fst(68,4-68,16)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_038f66433b4dfbc7f814304ee1017244 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_038f66433b4dfbc7f814304ee1017244 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_038f66433b4dfbc7f814304ee1017244))
  :named refinement_kinding_Tm_refine_038f66433b4dfbc7f814304ee1017244))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(72,6-72,18); use=FStar.Reflection.V2.Compare.fst(68,4-68,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_038f66433b4dfbc7f814304ee1017244 @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.universe)
      ;; def=FStar.Order.fst(72,10-72,17); use=FStar.Reflection.V2.Compare.fst(68,4-68,16)
      (Valid
       ;; def=FStar.Order.fst(72,10-72,17); use=FStar.Reflection.V2.Compare.fst(68,4-68,16)
       (Prims.precedes
        U_zero
        U_zero
        FStar.Stubs.Reflection.Types.universe
        (Prims.list U_zero FStar.Stubs.Reflection.Types.universe)
        @x1
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_038f66433b4dfbc7f814304ee1017244 @x2)))
    :qid refinement_interpretation_Tm_refine_038f66433b4dfbc7f814304ee1017244))
  :named refinement_interpretation_Tm_refine_038f66433b4dfbc7f814304ee1017244))
; haseq for Tm_refine_038f66433b4dfbc7f814304ee1017244
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(72,6-72,18); use=FStar.Reflection.V2.Compare.fst(68,4-68,16)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_038f66433b4dfbc7f814304ee1017244 @x0)))
     (Valid (Prims.hasEq U_zero FStar.Stubs.Reflection.Types.universe)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_038f66433b4dfbc7f814304ee1017244 @x0))))
    :qid haseqTm_refine_038f66433b4dfbc7f814304ee1017244))
  :named haseqTm_refine_038f66433b4dfbc7f814304ee1017244))

; Encoding query formula : forall (k: Prims.pure_post FStar.Order.order).
;   (forall (x: FStar.Order.order). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Uv_Zero? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._1 &&
;       Uv_Zero? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._2) /\
;     ~(Uv_Succ? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._1 &&
;       Uv_Succ? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._2) /\
;     ~(Uv_Max? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._1 &&
;       Uv_Max? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._2) /\
;     ~(Uv_BVar? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._1 &&
;       Uv_BVar? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._2) /\
;     ~(Uv_Name? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._1 &&
;       Uv_Name? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._2) /\
;     ~(Uv_Unif? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._1 &&
;       Uv_Unif? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._2) /\
;     ~(Uv_Unk? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._1 &&
;       Uv_Unk? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._2) /\
;     ~(Uv_Zero? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._1) /\
;     ~(Uv_Zero? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._2) /\
;     ~(Uv_Succ? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._1) /\
;     ~(Uv_Succ? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._2) /\
;     ~(Uv_Max? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._1) /\
;     ~(Uv_Max? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._2) /\
;     ~(Uv_BVar? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._1) /\
;     ~(Uv_BVar? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._2) /\
;     ~(Uv_Name? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._1) /\
;     ~(Uv_Name? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._2) /\
;     ~(Uv_Unif? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._1) /\
;     ~(Uv_Unif? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._2) /\
;     ~(Uv_Unk? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._1) ==>
;     Prims.l_False) /\
;   (~(Uv_Zero? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._1 &&
;       Uv_Zero? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;           ._2) ==>
;     (forall (b: FStar.Stubs.Reflection.Types.universe) (b: FStar.Stubs.Reflection.Types.universe).
;         (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;         FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2) ==
;         (FStar.Stubs.Reflection.V2.Data.Uv_Succ b,
;         FStar.Stubs.Reflection.V2.Data.Uv_Succ b) ==>
;         b << u1 \/ b === u1 /\ b << u2) /\
;     (~(Uv_Succ? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;           FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;             ._1 &&
;         Uv_Succ? (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;           FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2)
;             ._2) ==>
;       (forall (b: FStar.Stubs.Reflection.V2.Data.universes)
;           (b: FStar.Stubs.Reflection.V2.Data.universes).
;           (FStar.Stubs.Reflection.V2.Builtins.inspect_universe u1,
;           FStar.Stubs.Reflection.V2.Builtins.inspect_universe u2) ==
;           (FStar.Stubs.Reflection.V2.Data.Uv_Max b,
;           FStar.Stubs.Reflection.V2.Data.Uv_Max b) ==>
;           (forall (x: FStar.Stubs.Reflection.Types.universe{x << b})
;               (y: FStar.Stubs.Reflection.Types.universe{y << b}).
;               (* - Could not prove post-condition *) y << b ==> x << u1 \/ x === u1 /\ y << u2))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec compare_universe’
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
       (HasType @x0 (Prims.pure_post U_zero FStar.Order.order))
       ;; def=Prims.fst(368,29-368,90); use=FStar.Reflection.V2.Compare.fst(64,2-79,19)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.Reflection.V2.Compare.fst(64,2-79,19)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.Reflection.V2.Compare.fst(64,2-79,19)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Reflection.V2.Compare.fst(64,2-79,19)
      (and
       (implies
        ;; def=FStar.Reflection.V2.Compare.fst(65,4-79,13); use=FStar.Reflection.V2.Compare.fst(65,4-79,13)
        (and
         ;; def=FStar.Reflection.V2.Compare.fst(65,4-65,20); use=FStar.Reflection.V2.Compare.fst(65,4-65,20)
         (not
          ;; def=FStar.Reflection.V2.Compare.fst(65,4-65,20); use=FStar.Reflection.V2.Compare.fst(65,4-65,20)
          (and
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Zero
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.universe_view
               FStar.Stubs.Reflection.V2.Data.universe_view
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_0)
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_1)))))
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Zero
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.universe_view
               FStar.Stubs.Reflection.V2.Data.universe_view
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_0)
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_1)))))))
         ;; def=FStar.Reflection.V2.Compare.fst(66,4-66,26); use=FStar.Reflection.V2.Compare.fst(66,4-66,26)
         (not
          ;; def=FStar.Reflection.V2.Compare.fst(66,4-66,26); use=FStar.Reflection.V2.Compare.fst(66,4-66,26)
          (and
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Succ
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.universe_view
               FStar.Stubs.Reflection.V2.Data.universe_view
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_0)
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_1)))))
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Succ
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.universe_view
               FStar.Stubs.Reflection.V2.Data.universe_view
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_0)
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_1)))))))
         ;; def=FStar.Reflection.V2.Compare.fst(67,4-67,26); use=FStar.Reflection.V2.Compare.fst(67,4-67,26)
         (not
          ;; def=FStar.Reflection.V2.Compare.fst(67,4-67,26); use=FStar.Reflection.V2.Compare.fst(67,4-67,26)
          (and
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Max
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.universe_view
               FStar.Stubs.Reflection.V2.Data.universe_view
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_0)
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_1)))))
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Max
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.universe_view
               FStar.Stubs.Reflection.V2.Data.universe_view
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_0)
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_1)))))))
         ;; def=FStar.Reflection.V2.Compare.fst(69,4-69,26); use=FStar.Reflection.V2.Compare.fst(69,4-69,26)
         (not
          ;; def=FStar.Reflection.V2.Compare.fst(69,4-69,26); use=FStar.Reflection.V2.Compare.fst(69,4-69,26)
          (and
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_BVar
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.universe_view
               FStar.Stubs.Reflection.V2.Data.universe_view
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_0)
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_1)))))
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_BVar
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.universe_view
               FStar.Stubs.Reflection.V2.Data.universe_view
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_0)
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_1)))))))
         ;; def=FStar.Reflection.V2.Compare.fst(70,4-70,26); use=FStar.Reflection.V2.Compare.fst(70,4-70,26)
         (not
          ;; def=FStar.Reflection.V2.Compare.fst(70,4-70,26); use=FStar.Reflection.V2.Compare.fst(70,4-70,26)
          (and
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Name
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.universe_view
               FStar.Stubs.Reflection.V2.Data.universe_view
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_0)
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_1)))))
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Name
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.universe_view
               FStar.Stubs.Reflection.V2.Data.universe_view
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_0)
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_1)))))))
         ;; def=FStar.Reflection.V2.Compare.fst(71,4-71,26); use=FStar.Reflection.V2.Compare.fst(71,4-71,26)
         (not
          ;; def=FStar.Reflection.V2.Compare.fst(71,4-71,26); use=FStar.Reflection.V2.Compare.fst(71,4-71,26)
          (and
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unif
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.universe_view
               FStar.Stubs.Reflection.V2.Data.universe_view
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_0)
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_1)))))
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unif
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.universe_view
               FStar.Stubs.Reflection.V2.Data.universe_view
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_0)
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_1)))))))
         ;; def=FStar.Reflection.V2.Compare.fst(72,4-72,18); use=FStar.Reflection.V2.Compare.fst(72,4-72,18)
         (not
          ;; def=FStar.Reflection.V2.Compare.fst(72,4-72,18); use=FStar.Reflection.V2.Compare.fst(72,4-72,18)
          (and
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unk
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.universe_view
               FStar.Stubs.Reflection.V2.Data.universe_view
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_0)
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_1)))))
           (BoxBool_proj_0
            (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unk
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.universe_view
               FStar.Stubs.Reflection.V2.Data.universe_view
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_0)
               (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                x_1e7d50258c90a67cd2d1434776b23416_1)))))))
         ;; def=FStar.Reflection.V2.Compare.fst(73,4-73,14); use=FStar.Reflection.V2.Compare.fst(73,4-73,14)
         (not
          ;; def=FStar.Reflection.V2.Compare.fst(73,4-73,14); use=FStar.Reflection.V2.Compare.fst(73,4-73,14)
          (BoxBool_proj_0
           (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Zero
            (FStar.Pervasives.Native.__proj__Mktuple2__item___1
             U_zero
             U_zero
             FStar.Stubs.Reflection.V2.Data.universe_view
             FStar.Stubs.Reflection.V2.Data.universe_view
             (FStar.Pervasives.Native.Mktuple2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_0)
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_1))))))
         ;; def=FStar.Reflection.V2.Compare.fst(73,23-73,33); use=FStar.Reflection.V2.Compare.fst(73,23-73,33)
         (not
          ;; def=FStar.Reflection.V2.Compare.fst(73,23-73,33); use=FStar.Reflection.V2.Compare.fst(73,23-73,33)
          (BoxBool_proj_0
           (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Zero
            (FStar.Pervasives.Native.__proj__Mktuple2__item___2
             U_zero
             U_zero
             FStar.Stubs.Reflection.V2.Data.universe_view
             FStar.Stubs.Reflection.V2.Data.universe_view
             (FStar.Pervasives.Native.Mktuple2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_0)
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_1))))))
         ;; def=FStar.Reflection.V2.Compare.fst(74,4-74,16); use=FStar.Reflection.V2.Compare.fst(74,4-74,16)
         (not
          ;; def=FStar.Reflection.V2.Compare.fst(74,4-74,16); use=FStar.Reflection.V2.Compare.fst(74,4-74,16)
          (BoxBool_proj_0
           (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Succ
            (FStar.Pervasives.Native.__proj__Mktuple2__item___1
             U_zero
             U_zero
             FStar.Stubs.Reflection.V2.Data.universe_view
             FStar.Stubs.Reflection.V2.Data.universe_view
             (FStar.Pervasives.Native.Mktuple2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_0)
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_1))))))
         ;; def=FStar.Reflection.V2.Compare.fst(74,25-74,37); use=FStar.Reflection.V2.Compare.fst(74,25-74,37)
         (not
          ;; def=FStar.Reflection.V2.Compare.fst(74,25-74,37); use=FStar.Reflection.V2.Compare.fst(74,25-74,37)
          (BoxBool_proj_0
           (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Succ
            (FStar.Pervasives.Native.__proj__Mktuple2__item___2
             U_zero
             U_zero
             FStar.Stubs.Reflection.V2.Data.universe_view
             FStar.Stubs.Reflection.V2.Data.universe_view
             (FStar.Pervasives.Native.Mktuple2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_0)
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_1))))))
         ;; def=FStar.Reflection.V2.Compare.fst(75,4-75,15); use=FStar.Reflection.V2.Compare.fst(75,4-75,15)
         (not
          ;; def=FStar.Reflection.V2.Compare.fst(75,4-75,15); use=FStar.Reflection.V2.Compare.fst(75,4-75,15)
          (BoxBool_proj_0
           (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Max
            (FStar.Pervasives.Native.__proj__Mktuple2__item___1
             U_zero
             U_zero
             FStar.Stubs.Reflection.V2.Data.universe_view
             FStar.Stubs.Reflection.V2.Data.universe_view
             (FStar.Pervasives.Native.Mktuple2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_0)
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_1))))))
         ;; def=FStar.Reflection.V2.Compare.fst(75,24-75,35); use=FStar.Reflection.V2.Compare.fst(75,24-75,35)
         (not
          ;; def=FStar.Reflection.V2.Compare.fst(75,24-75,35); use=FStar.Reflection.V2.Compare.fst(75,24-75,35)
          (BoxBool_proj_0
           (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Max
            (FStar.Pervasives.Native.__proj__Mktuple2__item___2
             U_zero
             U_zero
             FStar.Stubs.Reflection.V2.Data.universe_view
             FStar.Stubs.Reflection.V2.Data.universe_view
             (FStar.Pervasives.Native.Mktuple2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_0)
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_1))))))
         ;; def=FStar.Reflection.V2.Compare.fst(76,4-76,16); use=FStar.Reflection.V2.Compare.fst(76,4-76,16)
         (not
          ;; def=FStar.Reflection.V2.Compare.fst(76,4-76,16); use=FStar.Reflection.V2.Compare.fst(76,4-76,16)
          (BoxBool_proj_0
           (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_BVar
            (FStar.Pervasives.Native.__proj__Mktuple2__item___1
             U_zero
             U_zero
             FStar.Stubs.Reflection.V2.Data.universe_view
             FStar.Stubs.Reflection.V2.Data.universe_view
             (FStar.Pervasives.Native.Mktuple2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_0)
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_1))))))
         ;; def=FStar.Reflection.V2.Compare.fst(76,25-76,37); use=FStar.Reflection.V2.Compare.fst(76,25-76,37)
         (not
          ;; def=FStar.Reflection.V2.Compare.fst(76,25-76,37); use=FStar.Reflection.V2.Compare.fst(76,25-76,37)
          (BoxBool_proj_0
           (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_BVar
            (FStar.Pervasives.Native.__proj__Mktuple2__item___2
             U_zero
             U_zero
             FStar.Stubs.Reflection.V2.Data.universe_view
             FStar.Stubs.Reflection.V2.Data.universe_view
             (FStar.Pervasives.Native.Mktuple2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_0)
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_1))))))
         ;; def=FStar.Reflection.V2.Compare.fst(77,4-77,16); use=FStar.Reflection.V2.Compare.fst(77,4-77,16)
         (not
          ;; def=FStar.Reflection.V2.Compare.fst(77,4-77,16); use=FStar.Reflection.V2.Compare.fst(77,4-77,16)
          (BoxBool_proj_0
           (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Name
            (FStar.Pervasives.Native.__proj__Mktuple2__item___1
             U_zero
             U_zero
             FStar.Stubs.Reflection.V2.Data.universe_view
             FStar.Stubs.Reflection.V2.Data.universe_view
             (FStar.Pervasives.Native.Mktuple2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_0)
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_1))))))
         ;; def=FStar.Reflection.V2.Compare.fst(77,25-77,37); use=FStar.Reflection.V2.Compare.fst(77,25-77,37)
         (not
          ;; def=FStar.Reflection.V2.Compare.fst(77,25-77,37); use=FStar.Reflection.V2.Compare.fst(77,25-77,37)
          (BoxBool_proj_0
           (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Name
            (FStar.Pervasives.Native.__proj__Mktuple2__item___2
             U_zero
             U_zero
             FStar.Stubs.Reflection.V2.Data.universe_view
             FStar.Stubs.Reflection.V2.Data.universe_view
             (FStar.Pervasives.Native.Mktuple2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_0)
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_1))))))
         ;; def=FStar.Reflection.V2.Compare.fst(78,4-78,16); use=FStar.Reflection.V2.Compare.fst(78,4-78,16)
         (not
          ;; def=FStar.Reflection.V2.Compare.fst(78,4-78,16); use=FStar.Reflection.V2.Compare.fst(78,4-78,16)
          (BoxBool_proj_0
           (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unif
            (FStar.Pervasives.Native.__proj__Mktuple2__item___1
             U_zero
             U_zero
             FStar.Stubs.Reflection.V2.Data.universe_view
             FStar.Stubs.Reflection.V2.Data.universe_view
             (FStar.Pervasives.Native.Mktuple2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_0)
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_1))))))
         ;; def=FStar.Reflection.V2.Compare.fst(78,25-78,37); use=FStar.Reflection.V2.Compare.fst(78,25-78,37)
         (not
          ;; def=FStar.Reflection.V2.Compare.fst(78,25-78,37); use=FStar.Reflection.V2.Compare.fst(78,25-78,37)
          (BoxBool_proj_0
           (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unif
            (FStar.Pervasives.Native.__proj__Mktuple2__item___2
             U_zero
             U_zero
             FStar.Stubs.Reflection.V2.Data.universe_view
             FStar.Stubs.Reflection.V2.Data.universe_view
             (FStar.Pervasives.Native.Mktuple2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_0)
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_1))))))
         ;; def=FStar.Reflection.V2.Compare.fst(79,4-79,13); use=FStar.Reflection.V2.Compare.fst(79,4-79,13)
         (not
          ;; def=FStar.Reflection.V2.Compare.fst(79,4-79,13); use=FStar.Reflection.V2.Compare.fst(79,4-79,13)
          (BoxBool_proj_0
           (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Unk
            (FStar.Pervasives.Native.__proj__Mktuple2__item___1
             U_zero
             U_zero
             FStar.Stubs.Reflection.V2.Data.universe_view
             FStar.Stubs.Reflection.V2.Data.universe_view
             (FStar.Pervasives.Native.Mktuple2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_0)
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_1)))))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.Reflection.V2.Compare.fst(64,2-79,19)
        (not
         ;; def=FStar.Reflection.V2.Compare.fst(65,4-65,20); use=FStar.Reflection.V2.Compare.fst(65,4-65,20)
         (and
          (BoxBool_proj_0
           (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Zero
            (FStar.Pervasives.Native.__proj__Mktuple2__item___1
             U_zero
             U_zero
             FStar.Stubs.Reflection.V2.Data.universe_view
             FStar.Stubs.Reflection.V2.Data.universe_view
             (FStar.Pervasives.Native.Mktuple2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_0)
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_1)))))
          (BoxBool_proj_0
           (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Zero
            (FStar.Pervasives.Native.__proj__Mktuple2__item___2
             U_zero
             U_zero
             FStar.Stubs.Reflection.V2.Data.universe_view
             FStar.Stubs.Reflection.V2.Data.universe_view
             (FStar.Pervasives.Native.Mktuple2
              U_zero
              U_zero
              FStar.Stubs.Reflection.V2.Data.universe_view
              FStar.Stubs.Reflection.V2.Data.universe_view
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_0)
              (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
               x_1e7d50258c90a67cd2d1434776b23416_1)))))))
        ;; def=Prims.fst(355,2-355,39); use=FStar.Reflection.V2.Compare.fst(64,2-79,19)
        (and
         ;; def=Prims.fst(381,28-381,49); use=FStar.Reflection.V2.Compare.fst(64,2-79,19)
         (forall ((@x1 Term))
          (! (implies
            (HasType @x1 FStar.Stubs.Reflection.Types.universe)
            ;; def=Prims.fst(381,28-381,49); use=FStar.Reflection.V2.Compare.fst(64,2-79,19)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 FStar.Stubs.Reflection.Types.universe)
                ;; def=FStar.Reflection.V2.Compare.fst(64,8-66,26); use=FStar.Reflection.V2.Compare.fst(64,8-66,26)
                (=
                 (FStar.Pervasives.Native.Mktuple2
                  U_zero
                  U_zero
                  FStar.Stubs.Reflection.V2.Data.universe_view
                  FStar.Stubs.Reflection.V2.Data.universe_view
                  (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                   x_1e7d50258c90a67cd2d1434776b23416_0)
                  (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                   x_1e7d50258c90a67cd2d1434776b23416_1))
                 (FStar.Pervasives.Native.Mktuple2
                  U_zero
                  U_zero
                  FStar.Stubs.Reflection.V2.Data.universe_view
                  FStar.Stubs.Reflection.V2.Data.universe_view
                  (FStar.Stubs.Reflection.V2.Data.Uv_Succ @x1)
                  (FStar.Stubs.Reflection.V2.Data.Uv_Succ @x2))))
               ;; def=FStar.Reflection.V2.Compare.fst(63,26-79,19); use=FStar.Reflection.V2.Compare.fst(66,50-66,52)
               (or
                label_2
                ;; def=FStar.Reflection.V2.Compare.fst(64,2-79,19); use=FStar.Reflection.V2.Compare.fst(66,50-66,52)
                (Valid
                 ;; def=FStar.Reflection.V2.Compare.fst(64,2-79,19); use=FStar.Reflection.V2.Compare.fst(66,50-66,52)
                 (Prims.precedes
                  U_zero
                  U_zero
                  FStar.Stubs.Reflection.Types.universe
                  FStar.Stubs.Reflection.Types.universe
                  @x1
                  x_1e7d50258c90a67cd2d1434776b23416_0))
                ;; def=FStar.Reflection.V2.Compare.fst(63,26-79,19); use=FStar.Reflection.V2.Compare.fst(66,50-66,52)
                (and
                 ;; def=FStar.Reflection.V2.Compare.fst(63,26-63,28); use=FStar.Reflection.V2.Compare.fst(66,50-66,52)
                 (Valid
                  ;; def=FStar.Reflection.V2.Compare.fst(63,26-63,28); use=FStar.Reflection.V2.Compare.fst(66,50-66,52)
                  (Prims.op_Equals_Equals_Equals
                   U_zero
                   FStar.Stubs.Reflection.Types.universe
                   FStar.Stubs.Reflection.Types.universe
                   @x1
                   x_1e7d50258c90a67cd2d1434776b23416_0))
                 ;; def=FStar.Reflection.V2.Compare.fst(64,2-79,19); use=FStar.Reflection.V2.Compare.fst(66,50-66,52)
                 (Valid
                  ;; def=FStar.Reflection.V2.Compare.fst(64,2-79,19); use=FStar.Reflection.V2.Compare.fst(66,50-66,52)
                  (Prims.precedes
                   U_zero
                   U_zero
                   FStar.Stubs.Reflection.Types.universe
                   FStar.Stubs.Reflection.Types.universe
                   @x2
                   x_1e7d50258c90a67cd2d1434776b23416_1)))))
              :qid @query.3)))
           :qid @query.2))
         (implies
          ;; def=Prims.fst(355,19-355,21); use=FStar.Reflection.V2.Compare.fst(64,2-79,19)
          (not
           ;; def=FStar.Reflection.V2.Compare.fst(66,4-66,26); use=FStar.Reflection.V2.Compare.fst(66,4-66,26)
           (and
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Succ
              (FStar.Pervasives.Native.__proj__Mktuple2__item___1
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.universe_view
               FStar.Stubs.Reflection.V2.Data.universe_view
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.universe_view
                FStar.Stubs.Reflection.V2.Data.universe_view
                (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                 x_1e7d50258c90a67cd2d1434776b23416_0)
                (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                 x_1e7d50258c90a67cd2d1434776b23416_1)))))
            (BoxBool_proj_0
             (FStar.Stubs.Reflection.V2.Data.uu___is_Uv_Succ
              (FStar.Pervasives.Native.__proj__Mktuple2__item___2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.universe_view
               FStar.Stubs.Reflection.V2.Data.universe_view
               (FStar.Pervasives.Native.Mktuple2
                U_zero
                U_zero
                FStar.Stubs.Reflection.V2.Data.universe_view
                FStar.Stubs.Reflection.V2.Data.universe_view
                (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                 x_1e7d50258c90a67cd2d1434776b23416_0)
                (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                 x_1e7d50258c90a67cd2d1434776b23416_1)))))))
          ;; def=Prims.fst(381,28-381,49); use=FStar.Reflection.V2.Compare.fst(64,2-79,19)
          (forall ((@x1 Term))
           (! (implies
             (HasType @x1 FStar.Stubs.Reflection.V2.Data.universes)
             ;; def=Prims.fst(381,28-381,49); use=FStar.Reflection.V2.Compare.fst(64,2-79,19)
             (forall ((@x2 Term))
              (! (implies
                (and
                 (HasType @x2 FStar.Stubs.Reflection.V2.Data.universes)
                 ;; def=FStar.Reflection.V2.Compare.fst(64,8-67,26); use=FStar.Reflection.V2.Compare.fst(64,8-67,26)
                 (=
                  (FStar.Pervasives.Native.Mktuple2
                   U_zero
                   U_zero
                   FStar.Stubs.Reflection.V2.Data.universe_view
                   FStar.Stubs.Reflection.V2.Data.universe_view
                   (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                    x_1e7d50258c90a67cd2d1434776b23416_0)
                   (FStar.Stubs.Reflection.V2.Builtins.inspect_universe
                    x_1e7d50258c90a67cd2d1434776b23416_1))
                  (FStar.Pervasives.Native.Mktuple2
                   U_zero
                   U_zero
                   FStar.Stubs.Reflection.V2.Data.universe_view
                   FStar.Stubs.Reflection.V2.Data.universe_view
                   (FStar.Stubs.Reflection.V2.Data.Uv_Max @x1)
                   (FStar.Stubs.Reflection.V2.Data.Uv_Max @x2))))
                ;; def=FStar.Reflection.V2.Compare.fst(64,2-79,19); use=FStar.Reflection.V2.Compare.fst(64,2-79,19)
                (forall ((@x3 Term) (@x4 Term))
                 (! (implies
                   (and
                    (HasType @x3 (Tm_refine_038f66433b4dfbc7f814304ee1017244 @x1))
                    (HasType @x4 (Tm_refine_038f66433b4dfbc7f814304ee1017244 @x2))
                    ;; def=FStar.Order.fst(72,26-72,33); use=FStar.Reflection.V2.Compare.fst(68,56-68,57)
                    (Valid
                     ;; def=FStar.Order.fst(72,26-72,33); use=FStar.Reflection.V2.Compare.fst(68,56-68,57)
                     (Prims.precedes
                      U_zero
                      U_zero
                      FStar.Stubs.Reflection.Types.universe
                      (Prims.list U_zero FStar.Stubs.Reflection.Types.universe)
                      @x4
                      @x2)))
                   ;; def=FStar.Reflection.V2.Compare.fst(63,26-79,19); use=FStar.Reflection.V2.Compare.fst(68,56-68,57)
                   (or
                    label_3
                    ;; def=FStar.Reflection.V2.Compare.fst(64,2-79,19); use=FStar.Reflection.V2.Compare.fst(68,56-68,57)
                    (Valid
                     ;; def=FStar.Reflection.V2.Compare.fst(64,2-79,19); use=FStar.Reflection.V2.Compare.fst(68,56-68,57)
                     (Prims.precedes
                      U_zero
                      U_zero
                      FStar.Stubs.Reflection.Types.universe
                      FStar.Stubs.Reflection.Types.universe
                      @x3
                      x_1e7d50258c90a67cd2d1434776b23416_0))
                    ;; def=FStar.Reflection.V2.Compare.fst(63,26-79,19); use=FStar.Reflection.V2.Compare.fst(68,56-68,57)
                    (and
                     ;; def=FStar.Reflection.V2.Compare.fst(63,26-63,28); use=FStar.Reflection.V2.Compare.fst(68,56-68,57)
                     (Valid
                      ;; def=FStar.Reflection.V2.Compare.fst(63,26-63,28); use=FStar.Reflection.V2.Compare.fst(68,56-68,57)
                      (Prims.op_Equals_Equals_Equals
                       U_zero
                       FStar.Stubs.Reflection.Types.universe
                       FStar.Stubs.Reflection.Types.universe
                       @x3
                       x_1e7d50258c90a67cd2d1434776b23416_0))
                     ;; def=FStar.Reflection.V2.Compare.fst(64,2-79,19); use=FStar.Reflection.V2.Compare.fst(68,56-68,57)
                     (Valid
                      ;; def=FStar.Reflection.V2.Compare.fst(64,2-79,19); use=FStar.Reflection.V2.Compare.fst(68,56-68,57)
                      (Prims.precedes
                       U_zero
                       U_zero
                       FStar.Stubs.Reflection.Types.universe
                       FStar.Stubs.Reflection.Types.universe
                       @x4
                       x_1e7d50258c90a67cd2d1434776b23416_1)))))
                  :qid @query.6)))
               :qid @query.5)))
            :qid @query.4)))))))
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

; QUERY ID: (FStar.Reflection.V2.Compare.compare_universe, 1)
; STATUS: unsat
