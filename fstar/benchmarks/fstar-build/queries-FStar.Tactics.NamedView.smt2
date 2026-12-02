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
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Stubs.Reflection.Types.universe () Term)
(declare-fun FStar.Stubs.Reflection.Types.universe_uvar () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.universes () Term)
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
; Constructor
(declare-fun FStar.Tactics.NamedView.Uv_BVar (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Uv_BVar_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Uv_Max (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Uv_Max_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Uv_Name (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Uv_Name_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Uv_Succ (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Uv_Succ_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Uv_Unif (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Uv_Unif_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Uv_Unk () Term)
; data constructor proxy: FStar.Tactics.NamedView.Uv_Unk
(declare-fun FStar.Tactics.NamedView.Uv_Unk@tok () Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Uv_Zero () Term)
; data constructor proxy: FStar.Tactics.NamedView.Uv_Zero
(declare-fun FStar.Tactics.NamedView.Uv_Zero@tok () Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.named_universe_view () Term)
(declare-fun FStar.Tactics.NamedView.univ_name () Term)
(declare-fun FStar.Tactics.NamedView.universe () Term)
(declare-fun FStar.Tactics.NamedView.uu___is_Uv_Succ (Term) Term)
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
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
(declare-fun Prims.int () Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.string () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_82914602a13807f685e45dd78cc5636a () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
(define-fun is-FStar.Stubs.Tactics.Common.NotAListLiteral ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 102) (= __@x0 FStar.Stubs.Tactics.Common.NotAListLiteral)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.SKIP ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 117) (= __@x0 FStar.Stubs.Tactics.Common.SKIP)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.Stop ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 121) (= __@x0 FStar.Stubs.Tactics.Common.Stop)))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Uv_BVar ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 145)
  (= __@x0 (FStar.Tactics.NamedView.Uv_BVar (FStar.Tactics.NamedView.Uv_BVar_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Uv_Max ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 140)
  (= __@x0 (FStar.Tactics.NamedView.Uv_Max (FStar.Tactics.NamedView.Uv_Max_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Uv_Name ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 150)
  (= __@x0 (FStar.Tactics.NamedView.Uv_Name (FStar.Tactics.NamedView.Uv_Name_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Uv_Succ ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 135)
  (= __@x0 (FStar.Tactics.NamedView.Uv_Succ (FStar.Tactics.NamedView.Uv_Succ_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Uv_Unif ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 155)
  (= __@x0 (FStar.Tactics.NamedView.Uv_Unif (FStar.Tactics.NamedView.Uv_Unif_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Uv_Unk ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 160) (= __@x0 FStar.Tactics.NamedView.Uv_Unk)))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Uv_Zero ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 133) (= __@x0 FStar.Tactics.NamedView.Uv_Zero)))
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
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(59,4-59,11); use=FStar.Tactics.NamedView.fsti(59,4-59,11)
  (forall ((@x0 Term))
   (! (= 145 (Term_constr_id (FStar.Tactics.NamedView.Uv_BVar @x0)))
    :pattern ((FStar.Tactics.NamedView.Uv_BVar @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Uv_BVar))
  :named constructor_distinct_FStar.Tactics.NamedView.Uv_BVar))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(58,4-58,10); use=FStar.Tactics.NamedView.fsti(58,4-58,10)
  (forall ((@x0 Term))
   (! (= 140 (Term_constr_id (FStar.Tactics.NamedView.Uv_Max @x0)))
    :pattern ((FStar.Tactics.NamedView.Uv_Max @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Uv_Max))
  :named constructor_distinct_FStar.Tactics.NamedView.Uv_Max))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(60,4-60,11); use=FStar.Tactics.NamedView.fsti(60,4-60,11)
  (forall ((@x0 Term))
   (! (= 150 (Term_constr_id (FStar.Tactics.NamedView.Uv_Name @x0)))
    :pattern ((FStar.Tactics.NamedView.Uv_Name @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Uv_Name))
  :named constructor_distinct_FStar.Tactics.NamedView.Uv_Name))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(57,4-57,11); use=FStar.Tactics.NamedView.fsti(57,4-57,11)
  (forall ((@x0 Term))
   (! (= 135 (Term_constr_id (FStar.Tactics.NamedView.Uv_Succ @x0)))
    :pattern ((FStar.Tactics.NamedView.Uv_Succ @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Uv_Succ))
  :named constructor_distinct_FStar.Tactics.NamedView.Uv_Succ))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(61,4-61,11); use=FStar.Tactics.NamedView.fsti(61,4-61,11)
  (forall ((@x0 Term))
   (! (= 155 (Term_constr_id (FStar.Tactics.NamedView.Uv_Unif @x0)))
    :pattern ((FStar.Tactics.NamedView.Uv_Unif @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Uv_Unif))
  :named constructor_distinct_FStar.Tactics.NamedView.Uv_Unif))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (= 160 (Term_constr_id FStar.Tactics.NamedView.Uv_Unk))
  :named constructor_distinct_FStar.Tactics.NamedView.Uv_Unk))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (= 133 (Term_constr_id FStar.Tactics.NamedView.Uv_Zero))
  :named constructor_distinct_FStar.Tactics.NamedView.Uv_Zero))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (= 127 (Term_constr_id FStar.Tactics.NamedView.named_universe_view))
  :named constructor_distinct_FStar.Tactics.NamedView.named_universe_view))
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
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(59,4-59,11); use=FStar.Tactics.NamedView.fsti(59,4-59,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Uv_BVar @x1)
      FStar.Tactics.NamedView.named_universe_view)
     (HasTypeFuel @u0 @x1 Prims.nat))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Uv_BVar @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid data_elim_FStar.Tactics.NamedView.Uv_BVar))
  :named data_elim_FStar.Tactics.NamedView.Uv_BVar))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(58,4-58,10); use=FStar.Tactics.NamedView.fsti(58,4-58,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Uv_Max @x1)
      FStar.Tactics.NamedView.named_universe_view)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.universes))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Uv_Max @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid data_elim_FStar.Tactics.NamedView.Uv_Max))
  :named data_elim_FStar.Tactics.NamedView.Uv_Max))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(60,4-60,11); use=FStar.Tactics.NamedView.fsti(60,4-60,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Uv_Name @x1)
      FStar.Tactics.NamedView.named_universe_view)
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.univ_name))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Uv_Name @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid data_elim_FStar.Tactics.NamedView.Uv_Name))
  :named data_elim_FStar.Tactics.NamedView.Uv_Name))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(57,4-57,11); use=FStar.Tactics.NamedView.fsti(57,4-57,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Uv_Succ @x1)
      FStar.Tactics.NamedView.named_universe_view)
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.universe))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Uv_Succ @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid data_elim_FStar.Tactics.NamedView.Uv_Succ))
  :named data_elim_FStar.Tactics.NamedView.Uv_Succ))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(61,4-61,11); use=FStar.Tactics.NamedView.fsti(61,4-61,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Uv_Unif @x1)
      FStar.Tactics.NamedView.named_universe_view)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.universe_uvar))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Uv_Unif @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid data_elim_FStar.Tactics.NamedView.Uv_Unif))
  :named data_elim_FStar.Tactics.NamedView.Uv_Unif))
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
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(59,4-59,11); use=FStar.Tactics.NamedView.fsti(59,4-59,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Prims.nat)
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Uv_BVar @x1)
      FStar.Tactics.NamedView.named_universe_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Uv_BVar @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Uv_BVar@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Uv_BVar@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(58,4-58,10); use=FStar.Tactics.NamedView.fsti(58,4-58,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.universes)
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Uv_Max @x1)
      FStar.Tactics.NamedView.named_universe_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Uv_Max @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Uv_Max@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Uv_Max@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(60,4-60,11); use=FStar.Tactics.NamedView.fsti(60,4-60,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.univ_name)
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Uv_Name @x1)
      FStar.Tactics.NamedView.named_universe_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Uv_Name @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Uv_Name@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Uv_Name@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(57,4-57,11); use=FStar.Tactics.NamedView.fsti(57,4-57,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.universe)
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Uv_Succ @x1)
      FStar.Tactics.NamedView.named_universe_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Uv_Succ @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Uv_Succ@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Uv_Succ@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(61,4-61,11); use=FStar.Tactics.NamedView.fsti(61,4-61,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.universe_uvar)
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Uv_Unif @x1)
      FStar.Tactics.NamedView.named_universe_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Uv_Unif @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Uv_Unif@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Uv_Unif@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(62,4-62,10); use=FStar.Tactics.NamedView.fsti(62,4-62,10)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Tactics.NamedView.Uv_Unk FStar.Tactics.NamedView.named_universe_view)
    :pattern
     ((HasTypeFuel @u0 FStar.Tactics.NamedView.Uv_Unk FStar.Tactics.NamedView.named_universe_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Uv_Unk@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Uv_Unk@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(56,4-56,11); use=FStar.Tactics.NamedView.fsti(56,4-56,11)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Tactics.NamedView.Uv_Zero FStar.Tactics.NamedView.named_universe_view)
    :pattern
     ((HasTypeFuel @u0 FStar.Tactics.NamedView.Uv_Zero FStar.Tactics.NamedView.named_universe_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Uv_Zero@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Uv_Zero@tok))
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
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_Succ; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(57,4-57,11); use=FStar.Tactics.NamedView.fsti(57,4-57,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Uv_Succ @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Uv_Succ @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_Succ @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Uv_Succ))
  :named disc_equation_FStar.Tactics.NamedView.Uv_Succ))
; equality for proxy
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.Uv_Unk@tok FStar.Tactics.NamedView.Uv_Unk)
  :named equality_tok_FStar.Tactics.NamedView.Uv_Unk@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.Uv_Zero@tok FStar.Tactics.NamedView.Uv_Zero)
  :named equality_tok_FStar.Tactics.NamedView.Uv_Zero@tok))
; Equation for FStar.Stubs.Reflection.V2.Data.universes
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universes; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (=
   FStar.Stubs.Reflection.V2.Data.universes
   (Prims.list U_zero FStar.Stubs.Reflection.Types.universe))
  :named equation_FStar.Stubs.Reflection.V2.Data.universes))
; Equation for FStar.Tactics.NamedView.univ_name
;;; Fact-ids: Name FStar.Tactics.NamedView.univ_name; Namespace FStar.Tactics.NamedView
(assert
 (! (=
   FStar.Tactics.NamedView.univ_name
   (FStar.Pervasives.Native.tuple2 U_zero U_zero Prims.string (FStar.Range.range Dummy_value)))
  :named equation_FStar.Tactics.NamedView.univ_name))
; Equation for FStar.Tactics.NamedView.universe
;;; Fact-ids: Name FStar.Tactics.NamedView.universe; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.universe FStar.Stubs.Reflection.Types.universe)
  :named equation_FStar.Tactics.NamedView.universe))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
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
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(55,5-55,24); use=FStar.Tactics.NamedView.fsti(55,5-55,24)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Tactics.NamedView.named_universe_view)
     (or
      (is-FStar.Tactics.NamedView.Uv_Zero @x1)
      (is-FStar.Tactics.NamedView.Uv_Succ @x1)
      (is-FStar.Tactics.NamedView.Uv_Max @x1)
      (is-FStar.Tactics.NamedView.Uv_BVar @x1)
      (is-FStar.Tactics.NamedView.Uv_Name @x1)
      (is-FStar.Tactics.NamedView.Uv_Unif @x1)
      (is-FStar.Tactics.NamedView.Uv_Unk @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Tactics.NamedView.named_universe_view))
    :qid fuel_guarded_inversion_FStar.Tactics.NamedView.named_universe_view))
  :named fuel_guarded_inversion_FStar.Tactics.NamedView.named_universe_view))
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
;;; Fact-ids: Name FStar.Tactics.NamedView.univ_name; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.univ_name (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.univ_name))
; function token typing
;;; Fact-ids: Name FStar.Tactics.NamedView.universe; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.universe (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.universe))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named function_token_typing_Prims.string))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_82914602a13807f685e45dd78cc5636a
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Uv_Succ__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_82914602a13807f685e45dd78cc5636a))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_universe_view)))
  :named haseqTm_refine_82914602a13807f685e45dd78cc5636a))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.named_universe_view (Tm_type U_zero))
  :named kinding_FStar.Tactics.NamedView.named_universe_view@tok))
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
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(59,4-59,11); use=FStar.Tactics.NamedView.fsti(59,4-59,11)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Uv_BVar_@_0 (FStar.Tactics.NamedView.Uv_BVar @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Uv_BVar @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Uv_BVar_@_0))
  :named projection_inverse_FStar.Tactics.NamedView.Uv_BVar_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(58,4-58,10); use=FStar.Tactics.NamedView.fsti(58,4-58,10)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Uv_Max_@_0 (FStar.Tactics.NamedView.Uv_Max @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Uv_Max @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Uv_Max_@_0))
  :named projection_inverse_FStar.Tactics.NamedView.Uv_Max_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(60,4-60,11); use=FStar.Tactics.NamedView.fsti(60,4-60,11)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Uv_Name_@_0 (FStar.Tactics.NamedView.Uv_Name @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Uv_Name @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Uv_Name_@_0))
  :named projection_inverse_FStar.Tactics.NamedView.Uv_Name_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(57,4-57,11); use=FStar.Tactics.NamedView.fsti(57,4-57,11)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Uv_Succ_@_0 (FStar.Tactics.NamedView.Uv_Succ @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Uv_Succ @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Uv_Succ_@_0))
  :named projection_inverse_FStar.Tactics.NamedView.Uv_Succ_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(61,4-61,11); use=FStar.Tactics.NamedView.fsti(61,4-61,11)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Uv_Unif_@_0 (FStar.Tactics.NamedView.Uv_Unif @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Uv_Unif @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Uv_Unif_@_0))
  :named projection_inverse_FStar.Tactics.NamedView.Uv_Unif_@_0))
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
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Uv_Succ__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(57,4-57,11); use=FStar.Tactics.NamedView.fsti(57,4-57,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_82914602a13807f685e45dd78cc5636a)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_universe_view)
      ;; def=FStar.Tactics.NamedView.fsti(57,4-57,11); use=FStar.Tactics.NamedView.fsti(57,4-57,11)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Uv_Succ @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_82914602a13807f685e45dd78cc5636a))
    :qid refinement_interpretation_Tm_refine_82914602a13807f685e45dd78cc5636a))
  :named refinement_interpretation_Tm_refine_82914602a13807f685e45dd78cc5636a))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Uv_Succ__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_82914602a13807f685e45dd78cc5636a (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_82914602a13807f685e45dd78cc5636a))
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
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(59,4-59,11); use=FStar.Tactics.NamedView.fsti(59,4-59,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Uv_BVar @x1)
      FStar.Tactics.NamedView.named_universe_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.NamedView.Uv_BVar @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Uv_BVar @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Uv_BVar))
  :named subterm_ordering_FStar.Tactics.NamedView.Uv_BVar))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(58,4-58,10); use=FStar.Tactics.NamedView.fsti(58,4-58,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Uv_Max @x1)
      FStar.Tactics.NamedView.named_universe_view)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.Tactics.NamedView.Uv_Max @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Uv_Max @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Uv_Max))
  :named subterm_ordering_FStar.Tactics.NamedView.Uv_Max))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(60,4-60,11); use=FStar.Tactics.NamedView.fsti(60,4-60,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Uv_Name @x1)
      FStar.Tactics.NamedView.named_universe_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.NamedView.Uv_Name @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Uv_Name @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Uv_Name))
  :named subterm_ordering_FStar.Tactics.NamedView.Uv_Name))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(57,4-57,11); use=FStar.Tactics.NamedView.fsti(57,4-57,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Uv_Succ @x1)
      FStar.Tactics.NamedView.named_universe_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.NamedView.Uv_Succ @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Uv_Succ @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Uv_Succ))
  :named subterm_ordering_FStar.Tactics.NamedView.Uv_Succ))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(61,4-61,11); use=FStar.Tactics.NamedView.fsti(61,4-61,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Uv_Unif @x1)
      FStar.Tactics.NamedView.named_universe_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.NamedView.Uv_Unif @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Uv_Unif @x1)
       FStar.Tactics.NamedView.named_universe_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Uv_Unif))
  :named subterm_ordering_FStar.Tactics.NamedView.Uv_Unif))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universes; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.universes (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.V2.Data.universes))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.univ_name; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.univ_name (Tm_type U_zero))
  :named typing_FStar.Tactics.NamedView.univ_name))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.universe; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.universe (Tm_type U_zero))
  :named typing_FStar.Tactics.NamedView.universe))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_Succ; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(57,4-57,11); use=FStar.Tactics.NamedView.fsti(57,4-57,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_universe_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Uv_Succ @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_Succ @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Uv_Succ))
  :named typing_FStar.Tactics.NamedView.uu___is_Uv_Succ))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
; free var typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
; free var typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named typing_Prims.string))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.Uv_Unk@tok FStar.Tactics.NamedView.named_universe_view)
  :named typing_tok_FStar.Tactics.NamedView.Uv_Unk@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Tactics.NamedView.named_universe_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Zero; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Succ; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Max; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Name; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unif; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Uv_Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.Uv_Zero@tok FStar.Tactics.NamedView.named_universe_view)
  :named typing_tok_FStar.Tactics.NamedView.Uv_Zero@tok))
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

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_universe_view{Uv_Succ? _}).
;   (* - Could not prove post-condition *) ~(Uv_Succ? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Uv_Succ__item___0’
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
       (HasType @x0 Tm_refine_82914602a13807f685e45dd78cc5636a)
       ;; def=FStar.Tactics.NamedView.fsti(57,4-57,11); use=FStar.Tactics.NamedView.fsti(57,4-57,11)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(57,4-57,11); use=FStar.Tactics.NamedView.fsti(57,4-57,11)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Uv_Succ @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Uv_Succ__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Uv_Max (Term) Term)
(declare-fun Tm_refine_6078923c349de6ec41dd797ce0f793ee () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_Max; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(58,4-58,10); use=FStar.Tactics.NamedView.fsti(58,4-58,10)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Uv_Max @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Uv_Max @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_Max @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Uv_Max))
  :named disc_equation_FStar.Tactics.NamedView.Uv_Max))
; haseq for Tm_refine_6078923c349de6ec41dd797ce0f793ee
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Uv_Max__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_6078923c349de6ec41dd797ce0f793ee))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_universe_view)))
  :named haseqTm_refine_6078923c349de6ec41dd797ce0f793ee))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Uv_Max__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(58,4-58,10); use=FStar.Tactics.NamedView.fsti(58,4-58,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_6078923c349de6ec41dd797ce0f793ee)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_universe_view)
      ;; def=FStar.Tactics.NamedView.fsti(58,4-58,10); use=FStar.Tactics.NamedView.fsti(58,4-58,10)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Uv_Max @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_6078923c349de6ec41dd797ce0f793ee))
    :qid refinement_interpretation_Tm_refine_6078923c349de6ec41dd797ce0f793ee))
  :named refinement_interpretation_Tm_refine_6078923c349de6ec41dd797ce0f793ee))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Uv_Max__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_6078923c349de6ec41dd797ce0f793ee (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_6078923c349de6ec41dd797ce0f793ee))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_Max; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(58,4-58,10); use=FStar.Tactics.NamedView.fsti(58,4-58,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_universe_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Uv_Max @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_Max @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Uv_Max))
  :named typing_FStar.Tactics.NamedView.uu___is_Uv_Max))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_universe_view{Uv_Max? _}).
;   (* - Could not prove post-condition *) ~(Uv_Max? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Uv_Max__item___0’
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
       (HasType @x0 Tm_refine_6078923c349de6ec41dd797ce0f793ee)
       ;; def=FStar.Tactics.NamedView.fsti(58,4-58,10); use=FStar.Tactics.NamedView.fsti(58,4-58,10)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(58,4-58,10); use=FStar.Tactics.NamedView.fsti(58,4-58,10)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Uv_Max @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Uv_Max__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Uv_BVar (Term) Term)
(declare-fun Tm_refine_47d91bede15db6781395bb141c3d640d () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_BVar; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(59,4-59,11); use=FStar.Tactics.NamedView.fsti(59,4-59,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Uv_BVar @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Uv_BVar @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_BVar @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Uv_BVar))
  :named disc_equation_FStar.Tactics.NamedView.Uv_BVar))
; haseq for Tm_refine_47d91bede15db6781395bb141c3d640d
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Uv_BVar__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_47d91bede15db6781395bb141c3d640d))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_universe_view)))
  :named haseqTm_refine_47d91bede15db6781395bb141c3d640d))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Uv_BVar__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(59,4-59,11); use=FStar.Tactics.NamedView.fsti(59,4-59,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_47d91bede15db6781395bb141c3d640d)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_universe_view)
      ;; def=FStar.Tactics.NamedView.fsti(59,4-59,11); use=FStar.Tactics.NamedView.fsti(59,4-59,11)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Uv_BVar @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_47d91bede15db6781395bb141c3d640d))
    :qid refinement_interpretation_Tm_refine_47d91bede15db6781395bb141c3d640d))
  :named refinement_interpretation_Tm_refine_47d91bede15db6781395bb141c3d640d))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Uv_BVar__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_47d91bede15db6781395bb141c3d640d (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_47d91bede15db6781395bb141c3d640d))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_BVar; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(59,4-59,11); use=FStar.Tactics.NamedView.fsti(59,4-59,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_universe_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Uv_BVar @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_BVar @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Uv_BVar))
  :named typing_FStar.Tactics.NamedView.uu___is_Uv_BVar))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_universe_view{Uv_BVar? _}).
;   (* - Could not prove post-condition *) ~(Uv_BVar? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Uv_BVar__item___0’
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
       (HasType @x0 Tm_refine_47d91bede15db6781395bb141c3d640d)
       ;; def=FStar.Tactics.NamedView.fsti(59,4-59,11); use=FStar.Tactics.NamedView.fsti(59,4-59,11)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(59,4-59,11); use=FStar.Tactics.NamedView.fsti(59,4-59,11)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Uv_BVar @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Uv_BVar__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Uv_Name (Term) Term)
(declare-fun Tm_refine_69980a892705a9a64d8e676222efcd27 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_Name; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(60,4-60,11); use=FStar.Tactics.NamedView.fsti(60,4-60,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Uv_Name @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Uv_Name @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_Name @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Uv_Name))
  :named disc_equation_FStar.Tactics.NamedView.Uv_Name))
; haseq for Tm_refine_69980a892705a9a64d8e676222efcd27
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Uv_Name__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_69980a892705a9a64d8e676222efcd27))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_universe_view)))
  :named haseqTm_refine_69980a892705a9a64d8e676222efcd27))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Uv_Name__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(60,4-60,11); use=FStar.Tactics.NamedView.fsti(60,4-60,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_69980a892705a9a64d8e676222efcd27)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_universe_view)
      ;; def=FStar.Tactics.NamedView.fsti(60,4-60,11); use=FStar.Tactics.NamedView.fsti(60,4-60,11)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Uv_Name @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_69980a892705a9a64d8e676222efcd27))
    :qid refinement_interpretation_Tm_refine_69980a892705a9a64d8e676222efcd27))
  :named refinement_interpretation_Tm_refine_69980a892705a9a64d8e676222efcd27))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Uv_Name__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_69980a892705a9a64d8e676222efcd27 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_69980a892705a9a64d8e676222efcd27))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_Name; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(60,4-60,11); use=FStar.Tactics.NamedView.fsti(60,4-60,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_universe_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Uv_Name @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_Name @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Uv_Name))
  :named typing_FStar.Tactics.NamedView.uu___is_Uv_Name))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_universe_view{Uv_Name? _}).
;   (* - Could not prove post-condition *) ~(Uv_Name? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Uv_Name__item___0’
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
       (HasType @x0 Tm_refine_69980a892705a9a64d8e676222efcd27)
       ;; def=FStar.Tactics.NamedView.fsti(60,4-60,11); use=FStar.Tactics.NamedView.fsti(60,4-60,11)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(60,4-60,11); use=FStar.Tactics.NamedView.fsti(60,4-60,11)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Uv_Name @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Uv_Name__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Uv_Unif (Term) Term)
(declare-fun Tm_refine_46ecd4555b9cddd750f1c172ed151b64 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_Unif; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(61,4-61,11); use=FStar.Tactics.NamedView.fsti(61,4-61,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Uv_Unif @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Uv_Unif @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_Unif @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Uv_Unif))
  :named disc_equation_FStar.Tactics.NamedView.Uv_Unif))
; haseq for Tm_refine_46ecd4555b9cddd750f1c172ed151b64
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Uv_Unif__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_46ecd4555b9cddd750f1c172ed151b64))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_universe_view)))
  :named haseqTm_refine_46ecd4555b9cddd750f1c172ed151b64))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Uv_Unif__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(61,4-61,11); use=FStar.Tactics.NamedView.fsti(61,4-61,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_46ecd4555b9cddd750f1c172ed151b64)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_universe_view)
      ;; def=FStar.Tactics.NamedView.fsti(61,4-61,11); use=FStar.Tactics.NamedView.fsti(61,4-61,11)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Uv_Unif @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_46ecd4555b9cddd750f1c172ed151b64))
    :qid refinement_interpretation_Tm_refine_46ecd4555b9cddd750f1c172ed151b64))
  :named refinement_interpretation_Tm_refine_46ecd4555b9cddd750f1c172ed151b64))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Uv_Unif__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_46ecd4555b9cddd750f1c172ed151b64 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_46ecd4555b9cddd750f1c172ed151b64))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Uv_Unif; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(61,4-61,11); use=FStar.Tactics.NamedView.fsti(61,4-61,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_universe_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Uv_Unif @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Uv_Unif @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Uv_Unif))
  :named typing_FStar.Tactics.NamedView.uu___is_Uv_Unif))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_universe_view{Uv_Unif? _}).
;   (* - Could not prove post-condition *) ~(Uv_Unif? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Uv_Unif__item___0’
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
       (HasType @x0 Tm_refine_46ecd4555b9cddd750f1c172ed151b64)
       ;; def=FStar.Tactics.NamedView.fsti(61,4-61,11); use=FStar.Tactics.NamedView.fsti(61,4-61,11)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(61,4-61,11); use=FStar.Tactics.NamedView.fsti(61,4-61,11)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Uv_Unif @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Uv_Unif__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Char.char (Dummy_sort) Term)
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
(declare-fun FStar.Sealed.Inhabited.is_sealed (Universe Term Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.seal (Universe Term Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.sealed (Universe Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.sealed_ (Universe Term Term) Term)
(declare-fun FStar.Sealed.seal (Universe Term Term) Term)
(declare-fun FStar.Sealed.sealed (Universe Term) Term)
(declare-fun FStar.Stubs.Reflection.Types.fv () Term)
(declare-fun FStar.Stubs.Reflection.Types.name (Dummy_sort) Term)
(declare-fun FStar.Stubs.Reflection.Types.term () Term)
(declare-fun FStar.Stubs.Reflection.Types.typ () Term)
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
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Mknamedv_view (Term Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@ppname (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@sort (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@uniq (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.namedv_view () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.ppname_t () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.vconst () Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload (Term Term Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload_@head (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload_@subpats (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload_@univs (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload_@c (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload_@t (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload (Term Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload_@sort (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload_@v (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Pat_Cons (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Pat_Cons_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Pat_Constant (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Pat_Constant_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Pat_Dot_Term (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Pat_Dot_Term_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Pat_Var (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Pat_Var_@_0 (Term) Term)
(declare-fun FStar.Tactics.NamedView.namedv () Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.pattern () Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.pattern__Pat_Cons__payload () Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.pattern__Pat_Constant__payload () Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload () Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.pattern__Pat_Var__payload () Term)
(declare-fun FStar.Tactics.NamedView.term () Term)
(declare-fun FStar.Tactics.NamedView.uu___is_Pat_Constant (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Tm_refine_760215d17bae6326cab536ca4b3b4619 () Term)
(declare-fun Tm_refine_7e75d739e79b03c778243bc861740e44 (Universe Term Term) Term)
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
(define-fun is-FStar.Stubs.Reflection.V2.Data.Mknamedv_view ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 285)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Mknamedv_view
    (FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@uniq __@x0)
    (FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@sort __@x0)
    (FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@ppname __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 231)
  (=
   __@x0
   (FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload
    (FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload_@head __@x0)
    (FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload_@univs __@x0)
    (FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload_@subpats __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 226)
  (=
   __@x0
   (FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload
    (FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload_@c __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 241)
  (=
   __@x0
   (FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload
    (FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload_@t __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 236)
  (=
   __@x0
   (FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload
    (FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload_@v __@x0)
    (FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload_@sort __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Pat_Cons ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 251)
  (= __@x0 (FStar.Tactics.NamedView.Pat_Cons (FStar.Tactics.NamedView.Pat_Cons_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Pat_Constant ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 246)
  (= __@x0 (FStar.Tactics.NamedView.Pat_Constant (FStar.Tactics.NamedView.Pat_Constant_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Pat_Dot_Term ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 261)
  (= __@x0 (FStar.Tactics.NamedView.Pat_Dot_Term (FStar.Tactics.NamedView.Pat_Dot_Term_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Pat_Var ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 256)
  (= __@x0 (FStar.Tactics.NamedView.Pat_Var (FStar.Tactics.NamedView.Pat_Var_@_0 __@x0)))))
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
;;; Fact-ids: Name FStar.Char.char; Namespace FStar.Char
(assert
 (! ;; def=FStar.Char.fsti(33,4-33,8); use=FStar.Char.fsti(33,4-33,8)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.Char.char @u0)))
    :pattern ((FStar.Char.char @u0))
    :qid constructor_distinct_FStar.Char.char))
  :named constructor_distinct_FStar.Char.char))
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
;;; Fact-ids: Name FStar.Sealed.sealed; Namespace FStar.Sealed
(assert
 (! ;; def=FStar.Sealed.fsti(34,9-34,15); use=FStar.Sealed.fsti(34,9-34,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Sealed.sealed @u0 @x1)))
    :pattern ((FStar.Sealed.sealed @u0 @x1))
    :qid constructor_distinct_FStar.Sealed.sealed))
  :named constructor_distinct_FStar.Sealed.sealed))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.fv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 116 (Term_constr_id FStar.Stubs.Reflection.Types.fv))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.fv))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 110 (Term_constr_id FStar.Stubs.Reflection.Types.term))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.term))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 285 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Mknamedv_view))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Mknamedv_view))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 279 (Term_constr_id FStar.Stubs.Reflection.V2.Data.namedv_view))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.namedv_view))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 103 (Term_constr_id FStar.Stubs.Reflection.V2.Data.vconst))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.vconst))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(74,3-74,11); use=FStar.Tactics.NamedView.fsti(74,3-74,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 231 (Term_constr_id (FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload @x0 @x1 @x2)))
    :pattern ((FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload @x0 @x1 @x2))
    :qid constructor_distinct_FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload))
  :named constructor_distinct_FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(68,3-68,15); use=FStar.Tactics.NamedView.fsti(68,3-68,15)
  (forall ((@x0 Term))
   (! (= 226 (Term_constr_id (FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload @x0)))
    :pattern ((FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload))
  :named constructor_distinct_FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(87,3-87,15); use=FStar.Tactics.NamedView.fsti(87,3-87,15)
  (forall ((@x0 Term))
   (! (= 241 (Term_constr_id (FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload @x0)))
    :pattern ((FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload))
  :named constructor_distinct_FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(81,3-81,10); use=FStar.Tactics.NamedView.fsti(81,3-81,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 236 (Term_constr_id (FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload @x0 @x1)))
    :pattern ((FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload @x0 @x1))
    :qid constructor_distinct_FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload))
  :named constructor_distinct_FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(74,3-74,11); use=FStar.Tactics.NamedView.fsti(74,3-74,11)
  (forall ((@x0 Term))
   (! (= 251 (Term_constr_id (FStar.Tactics.NamedView.Pat_Cons @x0)))
    :pattern ((FStar.Tactics.NamedView.Pat_Cons @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Pat_Cons))
  :named constructor_distinct_FStar.Tactics.NamedView.Pat_Cons))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(68,3-68,15); use=FStar.Tactics.NamedView.fsti(68,3-68,15)
  (forall ((@x0 Term))
   (! (= 246 (Term_constr_id (FStar.Tactics.NamedView.Pat_Constant @x0)))
    :pattern ((FStar.Tactics.NamedView.Pat_Constant @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Pat_Constant))
  :named constructor_distinct_FStar.Tactics.NamedView.Pat_Constant))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(87,3-87,15); use=FStar.Tactics.NamedView.fsti(87,3-87,15)
  (forall ((@x0 Term))
   (! (= 261 (Term_constr_id (FStar.Tactics.NamedView.Pat_Dot_Term @x0)))
    :pattern ((FStar.Tactics.NamedView.Pat_Dot_Term @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Pat_Dot_Term))
  :named constructor_distinct_FStar.Tactics.NamedView.Pat_Dot_Term))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(81,3-81,10); use=FStar.Tactics.NamedView.fsti(81,3-81,10)
  (forall ((@x0 Term))
   (! (= 256 (Term_constr_id (FStar.Tactics.NamedView.Pat_Var @x0)))
    :pattern ((FStar.Tactics.NamedView.Pat_Var @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Pat_Var))
  :named constructor_distinct_FStar.Tactics.NamedView.Pat_Var))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! (= 220 (Term_constr_id FStar.Tactics.NamedView.pattern))
  :named constructor_distinct_FStar.Tactics.NamedView.pattern))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! (= 205 (Term_constr_id FStar.Tactics.NamedView.pattern__Pat_Cons__payload))
  :named constructor_distinct_FStar.Tactics.NamedView.pattern__Pat_Cons__payload))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! (= 200 (Term_constr_id FStar.Tactics.NamedView.pattern__Pat_Constant__payload))
  :named constructor_distinct_FStar.Tactics.NamedView.pattern__Pat_Constant__payload))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! (= 215 (Term_constr_id FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload))
  :named constructor_distinct_FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! (= 210 (Term_constr_id FStar.Tactics.NamedView.pattern__Pat_Var__payload))
  :named constructor_distinct_FStar.Tactics.NamedView.pattern__Pat_Var__payload))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.namedv_view)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (HasTypeFuel @u0 @x2 (FStar.Sealed.sealed U_zero FStar.Stubs.Reflection.Types.typ))
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.V2.Data.ppname_t)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.namedv_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Mknamedv_view))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Mknamedv_view))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(74,3-74,11); use=FStar.Tactics.NamedView.fsti(74,3-74,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload @x1 @x2 @x3)
      FStar.Tactics.NamedView.pattern__Pat_Cons__payload)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.fv)
      (HasTypeFuel
       @u0
       @x2
       (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.V2.Data.universes))
      (HasTypeFuel
       @u0
       @x3
       (Prims.list
        U_zero
        (FStar.Pervasives.Native.tuple2 U_zero U_zero FStar.Tactics.NamedView.pattern Prims.bool)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload @x1 @x2 @x3)
       FStar.Tactics.NamedView.pattern__Pat_Cons__payload))
    :qid data_elim_FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload))
  :named data_elim_FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(68,3-68,15); use=FStar.Tactics.NamedView.fsti(68,3-68,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload @x1)
      FStar.Tactics.NamedView.pattern__Pat_Constant__payload)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.vconst))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload @x1)
       FStar.Tactics.NamedView.pattern__Pat_Constant__payload))
    :qid data_elim_FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload))
  :named data_elim_FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(87,3-87,15); use=FStar.Tactics.NamedView.fsti(87,3-87,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload @x1)
      FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload)
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.option U_zero FStar.Tactics.NamedView.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload @x1)
       FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload))
    :qid data_elim_FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload))
  :named data_elim_FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(81,3-81,10); use=FStar.Tactics.NamedView.fsti(81,3-81,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload @x1 @x2)
      FStar.Tactics.NamedView.pattern__Pat_Var__payload)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.namedv)
      (HasTypeFuel @u0 @x2 (FStar.Sealed.sealed U_zero FStar.Stubs.Reflection.Types.typ))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload @x1 @x2)
       FStar.Tactics.NamedView.pattern__Pat_Var__payload))
    :qid data_elim_FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload))
  :named data_elim_FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(74,3-74,11); use=FStar.Tactics.NamedView.fsti(74,3-74,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Tactics.NamedView.Pat_Cons @x1) FStar.Tactics.NamedView.pattern)
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.pattern__Pat_Cons__payload))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Pat_Cons @x1)
       FStar.Tactics.NamedView.pattern))
    :qid data_elim_FStar.Tactics.NamedView.Pat_Cons))
  :named data_elim_FStar.Tactics.NamedView.Pat_Cons))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(68,3-68,15); use=FStar.Tactics.NamedView.fsti(68,3-68,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Pat_Constant @x1)
      FStar.Tactics.NamedView.pattern)
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.pattern__Pat_Constant__payload))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Pat_Constant @x1)
       FStar.Tactics.NamedView.pattern))
    :qid data_elim_FStar.Tactics.NamedView.Pat_Constant))
  :named data_elim_FStar.Tactics.NamedView.Pat_Constant))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(87,3-87,15); use=FStar.Tactics.NamedView.fsti(87,3-87,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Pat_Dot_Term @x1)
      FStar.Tactics.NamedView.pattern)
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Pat_Dot_Term @x1)
       FStar.Tactics.NamedView.pattern))
    :qid data_elim_FStar.Tactics.NamedView.Pat_Dot_Term))
  :named data_elim_FStar.Tactics.NamedView.Pat_Dot_Term))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(81,3-81,10); use=FStar.Tactics.NamedView.fsti(81,3-81,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Tactics.NamedView.Pat_Var @x1) FStar.Tactics.NamedView.pattern)
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.pattern__Pat_Var__payload))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.Tactics.NamedView.Pat_Var @x1) FStar.Tactics.NamedView.pattern))
    :qid data_elim_FStar.Tactics.NamedView.Pat_Var))
  :named data_elim_FStar.Tactics.NamedView.Pat_Var))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (HasTypeFuel @u0 @x2 (FStar.Sealed.sealed U_zero FStar.Stubs.Reflection.Types.typ))
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.V2.Data.ppname_t))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.namedv_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.namedv_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Mknamedv_view@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Mknamedv_view@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(74,3-74,11); use=FStar.Tactics.NamedView.fsti(74,3-74,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.fv)
      (HasTypeFuel
       @u0
       @x2
       (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.V2.Data.universes))
      (HasTypeFuel
       @u0
       @x3
       (Prims.list
        U_zero
        (FStar.Pervasives.Native.tuple2 U_zero U_zero FStar.Tactics.NamedView.pattern Prims.bool))))
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload @x1 @x2 @x3)
      FStar.Tactics.NamedView.pattern__Pat_Cons__payload))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload @x1 @x2 @x3)
       FStar.Tactics.NamedView.pattern__Pat_Cons__payload))
    :qid data_typing_intro_FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(68,3-68,15); use=FStar.Tactics.NamedView.fsti(68,3-68,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.vconst)
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload @x1)
      FStar.Tactics.NamedView.pattern__Pat_Constant__payload))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload @x1)
       FStar.Tactics.NamedView.pattern__Pat_Constant__payload))
    :qid data_typing_intro_FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(87,3-87,15); use=FStar.Tactics.NamedView.fsti(87,3-87,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.option U_zero FStar.Tactics.NamedView.term))
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload @x1)
      FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload @x1)
       FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload))
    :qid data_typing_intro_FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(81,3-81,10); use=FStar.Tactics.NamedView.fsti(81,3-81,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.namedv)
      (HasTypeFuel @u0 @x2 (FStar.Sealed.sealed U_zero FStar.Stubs.Reflection.Types.typ)))
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload @x1 @x2)
      FStar.Tactics.NamedView.pattern__Pat_Var__payload))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload @x1 @x2)
       FStar.Tactics.NamedView.pattern__Pat_Var__payload))
    :qid data_typing_intro_FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(74,3-74,11); use=FStar.Tactics.NamedView.fsti(74,3-74,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.pattern__Pat_Cons__payload)
     (HasTypeFuel @u0 (FStar.Tactics.NamedView.Pat_Cons @x1) FStar.Tactics.NamedView.pattern))
    :pattern
     ((HasTypeFuel @u0 (FStar.Tactics.NamedView.Pat_Cons @x1) FStar.Tactics.NamedView.pattern))
    :qid data_typing_intro_FStar.Tactics.NamedView.Pat_Cons@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Pat_Cons@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(68,3-68,15); use=FStar.Tactics.NamedView.fsti(68,3-68,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.pattern__Pat_Constant__payload)
     (HasTypeFuel @u0 (FStar.Tactics.NamedView.Pat_Constant @x1) FStar.Tactics.NamedView.pattern))
    :pattern
     ((HasTypeFuel @u0 (FStar.Tactics.NamedView.Pat_Constant @x1) FStar.Tactics.NamedView.pattern))
    :qid data_typing_intro_FStar.Tactics.NamedView.Pat_Constant@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Pat_Constant@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(87,3-87,15); use=FStar.Tactics.NamedView.fsti(87,3-87,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload)
     (HasTypeFuel @u0 (FStar.Tactics.NamedView.Pat_Dot_Term @x1) FStar.Tactics.NamedView.pattern))
    :pattern
     ((HasTypeFuel @u0 (FStar.Tactics.NamedView.Pat_Dot_Term @x1) FStar.Tactics.NamedView.pattern))
    :qid data_typing_intro_FStar.Tactics.NamedView.Pat_Dot_Term@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Pat_Dot_Term@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(81,3-81,10); use=FStar.Tactics.NamedView.fsti(81,3-81,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.pattern__Pat_Var__payload)
     (HasTypeFuel @u0 (FStar.Tactics.NamedView.Pat_Var @x1) FStar.Tactics.NamedView.pattern))
    :pattern
     ((HasTypeFuel @u0 (FStar.Tactics.NamedView.Pat_Var @x1) FStar.Tactics.NamedView.pattern))
    :qid data_typing_intro_FStar.Tactics.NamedView.Pat_Var@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Pat_Var@tok))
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
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Pat_Constant; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(68,3-68,15); use=FStar.Tactics.NamedView.fsti(68,3-68,15)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Pat_Constant @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Pat_Constant @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Pat_Constant @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Pat_Constant))
  :named disc_equation_FStar.Tactics.NamedView.Pat_Constant))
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
; Equation for FStar.Sealed.Inhabited.is_sealed
;;; Fact-ids: Name FStar.Sealed.Inhabited.is_sealed; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(36,4-36,13); use=FStar.Sealed.Inhabited.fst(36,4-36,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Sealed.Inhabited.is_sealed @u0 @x1 @x2 @x3) Prims.l_True)
    :pattern ((FStar.Sealed.Inhabited.is_sealed @u0 @x1 @x2 @x3))
    :qid equation_FStar.Sealed.Inhabited.is_sealed))
  :named equation_FStar.Sealed.Inhabited.is_sealed))
; Equation for FStar.Sealed.Inhabited.seal
;;; Fact-ids: Name FStar.Sealed.Inhabited.seal; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(48,4-48,8); use=FStar.Sealed.Inhabited.fst(48,4-48,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Sealed.Inhabited.seal @u0 @x1 @x2 @x3) (FStar.Sealed.seal @u0 @x1 @x3))
    :pattern ((FStar.Sealed.Inhabited.seal @u0 @x1 @x2 @x3))
    :qid equation_FStar.Sealed.Inhabited.seal))
  :named equation_FStar.Sealed.Inhabited.seal))
; Equation for FStar.Sealed.Inhabited.sealed
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(42,4-42,10); use=FStar.Sealed.Inhabited.fst(42,4-42,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Sealed.Inhabited.sealed @u0 @x1 @x2)
     (Tm_refine_7e75d739e79b03c778243bc861740e44 @u0 @x1 @x2))
    :pattern ((FStar.Sealed.Inhabited.sealed @u0 @x1 @x2))
    :qid equation_FStar.Sealed.Inhabited.sealed))
  :named equation_FStar.Sealed.Inhabited.sealed))
; Equation for FStar.Sealed.Inhabited.sealed_
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed_; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(30,4-30,11); use=FStar.Sealed.Inhabited.fst(30,4-30,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Sealed.Inhabited.sealed_ @u0 @x1 @x2) (FStar.Sealed.sealed @u0 @x1))
    :pattern ((FStar.Sealed.Inhabited.sealed_ @u0 @x1 @x2))
    :qid equation_FStar.Sealed.Inhabited.sealed_))
  :named equation_FStar.Sealed.Inhabited.sealed_))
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
; Equation for FStar.Stubs.Reflection.Types.typ
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.typ; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= FStar.Stubs.Reflection.Types.typ FStar.Stubs.Reflection.Types.term)
  :named equation_FStar.Stubs.Reflection.Types.typ))
; Equation for FStar.Stubs.Reflection.V2.Data.ppname_t
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.ppname_t; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (=
   FStar.Stubs.Reflection.V2.Data.ppname_t
   (FStar.Sealed.Inhabited.sealed U_zero Prims.string (BoxString (FString_const 0))))
  :named equation_FStar.Stubs.Reflection.V2.Data.ppname_t))
; Equation for FStar.Tactics.NamedView.namedv
;;; Fact-ids: Name FStar.Tactics.NamedView.namedv; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.namedv FStar.Stubs.Reflection.V2.Data.namedv_view)
  :named equation_FStar.Tactics.NamedView.namedv))
; Equation for FStar.Tactics.NamedView.term
;;; Fact-ids: Name FStar.Tactics.NamedView.term; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.term FStar.Stubs.Reflection.Types.term)
  :named equation_FStar.Tactics.NamedView.term))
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
; inversion axiom
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.namedv_view)
     (is-FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.namedv_view))
    :qid fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.namedv_view))
  :named fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.namedv_view))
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
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(66,5-66,12); use=FStar.Tactics.NamedView.fsti(66,5-66,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Tactics.NamedView.pattern)
     (or
      (is-FStar.Tactics.NamedView.Pat_Constant @x1)
      (is-FStar.Tactics.NamedView.Pat_Cons @x1)
      (is-FStar.Tactics.NamedView.Pat_Var @x1)
      (is-FStar.Tactics.NamedView.Pat_Dot_Term @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Tactics.NamedView.pattern))
    :qid fuel_guarded_inversion_FStar.Tactics.NamedView.pattern))
  :named fuel_guarded_inversion_FStar.Tactics.NamedView.pattern))
; inversion axiom
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(74,3-74,11); use=FStar.Tactics.NamedView.fsti(74,3-74,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.pattern__Pat_Cons__payload)
     (is-FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.pattern__Pat_Cons__payload))
    :qid fuel_guarded_inversion_FStar.Tactics.NamedView.pattern__Pat_Cons__payload))
  :named fuel_guarded_inversion_FStar.Tactics.NamedView.pattern__Pat_Cons__payload))
; inversion axiom
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(68,3-68,15); use=FStar.Tactics.NamedView.fsti(68,3-68,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.pattern__Pat_Constant__payload)
     (is-FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.pattern__Pat_Constant__payload))
    :qid fuel_guarded_inversion_FStar.Tactics.NamedView.pattern__Pat_Constant__payload))
  :named fuel_guarded_inversion_FStar.Tactics.NamedView.pattern__Pat_Constant__payload))
; inversion axiom
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(87,3-87,15); use=FStar.Tactics.NamedView.fsti(87,3-87,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload)
     (is-FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload))
    :qid fuel_guarded_inversion_FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload))
  :named fuel_guarded_inversion_FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload))
; inversion axiom
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(81,3-81,10); use=FStar.Tactics.NamedView.fsti(81,3-81,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.pattern__Pat_Var__payload)
     (is-FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.pattern__Pat_Var__payload))
    :qid fuel_guarded_inversion_FStar.Tactics.NamedView.pattern__Pat_Var__payload))
  :named fuel_guarded_inversion_FStar.Tactics.NamedView.pattern__Pat_Var__payload))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.fv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.fv (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.fv))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.term (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.term))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.typ; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.typ (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.typ))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.ppname_t; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.ppname_t (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.V2.Data.ppname_t))
; function token typing
;;; Fact-ids: Name FStar.Tactics.NamedView.namedv; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.namedv (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.namedv))
; function token typing
;;; Fact-ids: Name FStar.Tactics.NamedView.term; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.term (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.term))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; haseq for Tm_refine_760215d17bae6326cab536ca4b3b4619
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Pat_Constant__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_760215d17bae6326cab536ca4b3b4619))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.pattern)))
  :named haseqTm_refine_760215d17bae6326cab536ca4b3b4619))
; haseq for Tm_refine_7e75d739e79b03c778243bc861740e44
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(45,4-45,37); use=FStar.Sealed.Inhabited.fst(45,4-45,37)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7e75d739e79b03c778243bc861740e44 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.Sealed.Inhabited.sealed_ @u0 @x1 @x2))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7e75d739e79b03c778243bc861740e44 @u0 @x1 @x2))))
    :qid haseqTm_refine_7e75d739e79b03c778243bc861740e44))
  :named haseqTm_refine_7e75d739e79b03c778243bc861740e44))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.namedv_view (Tm_type U_zero))
  :named kinding_FStar.Stubs.Reflection.V2.Data.namedv_view@tok))
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.vconst (Tm_type U_zero))
  :named kinding_FStar.Stubs.Reflection.V2.Data.vconst@tok))
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.pattern (Tm_type U_zero))
  :named kinding_FStar.Tactics.NamedView.pattern@tok))
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.pattern__Pat_Cons__payload (Tm_type U_zero))
  :named kinding_FStar.Tactics.NamedView.pattern__Pat_Cons__payload@tok))
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.pattern__Pat_Constant__payload (Tm_type U_zero))
  :named kinding_FStar.Tactics.NamedView.pattern__Pat_Constant__payload@tok))
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload (Tm_type U_zero))
  :named kinding_FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload@tok))
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.pattern__Pat_Var__payload (Tm_type U_zero))
  :named kinding_FStar.Tactics.NamedView.pattern__Pat_Var__payload@tok))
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
; Lemma: FStar.Sealed.Inhabited.sealed_singleton
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed_singleton; Namespace FStar.Sealed.Inhabited
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (FStar.Sealed.Inhabited.sealed @u0 @x1 @x2)))
     ;; def=FStar.Sealed.Inhabited.fst(55,10-55,29); use=FStar.Sealed.Inhabited.fst(55,10-55,29)
     (= @x3 (FStar.Sealed.Inhabited.seal @u0 @x1 @x2 @x2)))
    :pattern ((FStar.Sealed.Inhabited.is_sealed @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Sealed.Inhabited.sealed_singleton))
  :named lemma_FStar.Sealed.Inhabited.sealed_singleton))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@ppname
      (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
     @x2)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@ppname))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@ppname))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@sort
      (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
     @x1)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@sort))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@sort))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@uniq
      (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@uniq))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@uniq))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(74,3-74,11); use=FStar.Tactics.NamedView.fsti(74,3-74,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload_@head
      (FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload @x0 @x1 @x2))
     @x0)
    :pattern ((FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload @x0 @x1 @x2))
    :qid projection_inverse_FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload_@head))
  :named projection_inverse_FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload_@head))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(74,3-74,11); use=FStar.Tactics.NamedView.fsti(74,3-74,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload_@subpats
      (FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload @x0 @x1 @x2))
     @x2)
    :pattern ((FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload @x0 @x1 @x2))
    :qid projection_inverse_FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload_@subpats))
  :named projection_inverse_FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload_@subpats))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(74,3-74,11); use=FStar.Tactics.NamedView.fsti(74,3-74,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload_@univs
      (FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload @x0 @x1 @x2))
     @x1)
    :pattern ((FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload @x0 @x1 @x2))
    :qid projection_inverse_FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload_@univs))
  :named projection_inverse_FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload_@univs))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(68,3-68,15); use=FStar.Tactics.NamedView.fsti(68,3-68,15)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload_@c
      (FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload @x0))
     @x0)
    :pattern ((FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload_@c))
  :named projection_inverse_FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload_@c))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(87,3-87,15); use=FStar.Tactics.NamedView.fsti(87,3-87,15)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload_@t
      (FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload @x0))
     @x0)
    :pattern ((FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload_@t))
  :named projection_inverse_FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload_@t))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(81,3-81,10); use=FStar.Tactics.NamedView.fsti(81,3-81,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload_@sort
      (FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload @x0 @x1))
     @x1)
    :pattern ((FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload @x0 @x1))
    :qid projection_inverse_FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload_@sort))
  :named projection_inverse_FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload_@sort))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(81,3-81,10); use=FStar.Tactics.NamedView.fsti(81,3-81,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload_@v
      (FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload @x0 @x1))
     @x0)
    :pattern ((FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload @x0 @x1))
    :qid projection_inverse_FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload_@v))
  :named projection_inverse_FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload_@v))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(74,3-74,11); use=FStar.Tactics.NamedView.fsti(74,3-74,11)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Pat_Cons_@_0 (FStar.Tactics.NamedView.Pat_Cons @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Pat_Cons @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Pat_Cons_@_0))
  :named projection_inverse_FStar.Tactics.NamedView.Pat_Cons_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(68,3-68,15); use=FStar.Tactics.NamedView.fsti(68,3-68,15)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Pat_Constant_@_0 (FStar.Tactics.NamedView.Pat_Constant @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Pat_Constant @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Pat_Constant_@_0))
  :named projection_inverse_FStar.Tactics.NamedView.Pat_Constant_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(87,3-87,15); use=FStar.Tactics.NamedView.fsti(87,3-87,15)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Pat_Dot_Term_@_0 (FStar.Tactics.NamedView.Pat_Dot_Term @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Pat_Dot_Term @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Pat_Dot_Term_@_0))
  :named projection_inverse_FStar.Tactics.NamedView.Pat_Dot_Term_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(81,3-81,10); use=FStar.Tactics.NamedView.fsti(81,3-81,10)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Pat_Var_@_0 (FStar.Tactics.NamedView.Pat_Var @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Pat_Var @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Pat_Var_@_0))
  :named projection_inverse_FStar.Tactics.NamedView.Pat_Var_@_0))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Pat_Constant__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(68,3-68,15); use=FStar.Tactics.NamedView.fsti(68,3-68,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_760215d17bae6326cab536ca4b3b4619)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.pattern)
      ;; def=FStar.Tactics.NamedView.fsti(68,3-68,15); use=FStar.Tactics.NamedView.fsti(68,3-68,15)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Pat_Constant @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_760215d17bae6326cab536ca4b3b4619))
    :qid refinement_interpretation_Tm_refine_760215d17bae6326cab536ca4b3b4619))
  :named refinement_interpretation_Tm_refine_760215d17bae6326cab536ca4b3b4619))
; refinement_interpretation
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(45,4-45,37); use=FStar.Sealed.Inhabited.fst(45,4-45,37)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7e75d739e79b03c778243bc861740e44 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Sealed.Inhabited.sealed_ @u2 @x3 @x4))
      ;; def=FStar.Sealed.Inhabited.fst(45,24-45,35); use=FStar.Sealed.Inhabited.fst(45,24-45,35)
      (Valid
       ;; def=FStar.Sealed.Inhabited.fst(45,24-45,35); use=FStar.Sealed.Inhabited.fst(45,24-45,35)
       (FStar.Sealed.Inhabited.is_sealed @u2 @x3 @x4 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7e75d739e79b03c778243bc861740e44 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7e75d739e79b03c778243bc861740e44))
  :named refinement_interpretation_Tm_refine_7e75d739e79b03c778243bc861740e44))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Pat_Constant__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_760215d17bae6326cab536ca4b3b4619 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_760215d17bae6326cab536ca4b3b4619))
; refinement kinding
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(45,4-45,37); use=FStar.Sealed.Inhabited.fst(45,4-45,37)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7e75d739e79b03c778243bc861740e44 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7e75d739e79b03c778243bc861740e44 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7e75d739e79b03c778243bc861740e44))
  :named refinement_kinding_Tm_refine_7e75d739e79b03c778243bc861740e44))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.namedv_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.namedv_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Mknamedv_view))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Mknamedv_view))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(74,3-74,11); use=FStar.Tactics.NamedView.fsti(74,3-74,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload @x1 @x2 @x3)
      FStar.Tactics.NamedView.pattern__Pat_Cons__payload)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload @x1 @x2 @x3)
       FStar.Tactics.NamedView.pattern__Pat_Cons__payload))
    :qid subterm_ordering_FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload))
  :named subterm_ordering_FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(68,3-68,15); use=FStar.Tactics.NamedView.fsti(68,3-68,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload @x1)
      FStar.Tactics.NamedView.pattern__Pat_Constant__payload)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload @x1)
       FStar.Tactics.NamedView.pattern__Pat_Constant__payload))
    :qid subterm_ordering_FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload))
  :named subterm_ordering_FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(87,3-87,15); use=FStar.Tactics.NamedView.fsti(87,3-87,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload @x1)
      FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload @x1)
       FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload))
    :qid subterm_ordering_FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload))
  :named subterm_ordering_FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(81,3-81,10); use=FStar.Tactics.NamedView.fsti(81,3-81,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload @x1 @x2)
      FStar.Tactics.NamedView.pattern__Pat_Var__payload)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload @x1 @x2)
       FStar.Tactics.NamedView.pattern__Pat_Var__payload))
    :qid subterm_ordering_FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload))
  :named subterm_ordering_FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(74,3-74,11); use=FStar.Tactics.NamedView.fsti(74,3-74,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Tactics.NamedView.Pat_Cons @x1) FStar.Tactics.NamedView.pattern)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.NamedView.Pat_Cons @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Pat_Cons @x1)
       FStar.Tactics.NamedView.pattern))
    :qid subterm_ordering_FStar.Tactics.NamedView.Pat_Cons))
  :named subterm_ordering_FStar.Tactics.NamedView.Pat_Cons))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(68,3-68,15); use=FStar.Tactics.NamedView.fsti(68,3-68,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Pat_Constant @x1)
      FStar.Tactics.NamedView.pattern)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.NamedView.Pat_Constant @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Pat_Constant @x1)
       FStar.Tactics.NamedView.pattern))
    :qid subterm_ordering_FStar.Tactics.NamedView.Pat_Constant))
  :named subterm_ordering_FStar.Tactics.NamedView.Pat_Constant))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(87,3-87,15); use=FStar.Tactics.NamedView.fsti(87,3-87,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Pat_Dot_Term @x1)
      FStar.Tactics.NamedView.pattern)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.NamedView.Pat_Dot_Term @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Pat_Dot_Term @x1)
       FStar.Tactics.NamedView.pattern))
    :qid subterm_ordering_FStar.Tactics.NamedView.Pat_Dot_Term))
  :named subterm_ordering_FStar.Tactics.NamedView.Pat_Dot_Term))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.pattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Constant__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Cons__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Var__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkpattern__Pat_Dot_Term__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.pattern; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Constant; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Cons; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(81,3-81,10); use=FStar.Tactics.NamedView.fsti(81,3-81,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Tactics.NamedView.Pat_Var @x1) FStar.Tactics.NamedView.pattern)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.NamedView.Pat_Var @x1))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.Tactics.NamedView.Pat_Var @x1) FStar.Tactics.NamedView.pattern))
    :qid subterm_ordering_FStar.Tactics.NamedView.Pat_Var))
  :named subterm_ordering_FStar.Tactics.NamedView.Pat_Var))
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
;;; Fact-ids: Name FStar.Char.char; Namespace FStar.Char
(assert
 (! ;; def=FStar.Char.fsti(33,4-33,8); use=FStar.Char.fsti(33,4-33,8)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Char.char @u0) Prims.eqtype)
    :pattern ((FStar.Char.char @u0))
    :qid typing_FStar.Char.char))
  :named typing_FStar.Char.char))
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
;;; Fact-ids: Name FStar.Sealed.Inhabited.is_sealed; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(36,4-36,13); use=FStar.Sealed.Inhabited.fst(36,4-36,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (FStar.Sealed.Inhabited.sealed_ @u0 @x1 @x2)))
     (HasType (FStar.Sealed.Inhabited.is_sealed @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.Sealed.Inhabited.is_sealed @u0 @x1 @x2 @x3))
    :qid typing_FStar.Sealed.Inhabited.is_sealed))
  :named typing_FStar.Sealed.Inhabited.is_sealed))
; free var typing
;;; Fact-ids: Name FStar.Sealed.Inhabited.seal; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(48,4-48,8); use=FStar.Sealed.Inhabited.fst(48,4-48,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 @x1))
     (HasType
      (FStar.Sealed.Inhabited.seal @u0 @x1 @x2 @x3)
      (FStar.Sealed.Inhabited.sealed @u0 @x1 @x2)))
    :pattern ((FStar.Sealed.Inhabited.seal @u0 @x1 @x2 @x3))
    :qid typing_FStar.Sealed.Inhabited.seal))
  :named typing_FStar.Sealed.Inhabited.seal))
; free var typing
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(42,4-42,10); use=FStar.Sealed.Inhabited.fst(42,4-42,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Sealed.Inhabited.sealed @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((FStar.Sealed.Inhabited.sealed @u0 @x1 @x2))
    :qid typing_FStar.Sealed.Inhabited.sealed))
  :named typing_FStar.Sealed.Inhabited.sealed))
; free var typing
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed_; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(30,4-30,11); use=FStar.Sealed.Inhabited.fst(30,4-30,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Sealed.Inhabited.sealed_ @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((FStar.Sealed.Inhabited.sealed_ @u0 @x1 @x2))
    :qid typing_FStar.Sealed.Inhabited.sealed_))
  :named typing_FStar.Sealed.Inhabited.sealed_))
; free var typing
;;; Fact-ids: Name FStar.Sealed.seal; Namespace FStar.Sealed
(assert
 (! ;; def=FStar.Sealed.fsti(47,4-47,8); use=FStar.Sealed.fsti(47,4-47,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Sealed.seal @u0 @x1 @x2) (FStar.Sealed.sealed @u0 @x1)))
    :pattern ((FStar.Sealed.seal @u0 @x1 @x2))
    :qid typing_FStar.Sealed.seal))
  :named typing_FStar.Sealed.seal))
; free var typing
;;; Fact-ids: Name FStar.Sealed.sealed; Namespace FStar.Sealed
(assert
 (! ;; def=FStar.Sealed.fsti(34,9-34,15); use=FStar.Sealed.fsti(34,9-34,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Sealed.sealed @u0 @x1) (Tm_type U_zero)))
    :pattern ((FStar.Sealed.sealed @u0 @x1))
    :qid typing_FStar.Sealed.sealed))
  :named typing_FStar.Sealed.sealed))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.fv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.fv (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.fv))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.term (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.term))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.typ; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.typ (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.typ))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.ppname_t; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.ppname_t (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.V2.Data.ppname_t))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.namedv; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.namedv (Tm_type U_zero))
  :named typing_FStar.Tactics.NamedView.namedv))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.term; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.term (Tm_type U_zero))
  :named typing_FStar.Tactics.NamedView.term))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Pat_Constant; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(68,3-68,15); use=FStar.Tactics.NamedView.fsti(68,3-68,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.pattern)
     (HasType (FStar.Tactics.NamedView.uu___is_Pat_Constant @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Pat_Constant @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Pat_Constant))
  :named typing_FStar.Tactics.NamedView.uu___is_Pat_Constant))
; free var typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.pattern{Pat_Constant? _}).
;   (* - Could not prove post-condition *) ~(Pat_Constant? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Pat_Constant__item___0’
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
       (HasType @x0 Tm_refine_760215d17bae6326cab536ca4b3b4619)
       ;; def=FStar.Tactics.NamedView.fsti(68,3-68,15); use=FStar.Tactics.NamedView.fsti(68,3-68,15)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(68,3-68,15); use=FStar.Tactics.NamedView.fsti(68,3-68,15)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Pat_Constant @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Pat_Constant__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Pat_Cons (Term) Term)
(declare-fun Tm_refine_1568b2d9001092df78423ad5031cadd0 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Pat_Cons; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(74,3-74,11); use=FStar.Tactics.NamedView.fsti(74,3-74,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Pat_Cons @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Pat_Cons @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Pat_Cons @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Pat_Cons))
  :named disc_equation_FStar.Tactics.NamedView.Pat_Cons))
; haseq for Tm_refine_1568b2d9001092df78423ad5031cadd0
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Pat_Cons__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_1568b2d9001092df78423ad5031cadd0))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.pattern)))
  :named haseqTm_refine_1568b2d9001092df78423ad5031cadd0))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Pat_Cons__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(74,3-74,11); use=FStar.Tactics.NamedView.fsti(74,3-74,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_1568b2d9001092df78423ad5031cadd0)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.pattern)
      ;; def=FStar.Tactics.NamedView.fsti(74,3-74,11); use=FStar.Tactics.NamedView.fsti(74,3-74,11)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Pat_Cons @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_1568b2d9001092df78423ad5031cadd0))
    :qid refinement_interpretation_Tm_refine_1568b2d9001092df78423ad5031cadd0))
  :named refinement_interpretation_Tm_refine_1568b2d9001092df78423ad5031cadd0))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Pat_Cons__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_1568b2d9001092df78423ad5031cadd0 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_1568b2d9001092df78423ad5031cadd0))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Pat_Cons; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(74,3-74,11); use=FStar.Tactics.NamedView.fsti(74,3-74,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.pattern)
     (HasType (FStar.Tactics.NamedView.uu___is_Pat_Cons @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Pat_Cons @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Pat_Cons))
  :named typing_FStar.Tactics.NamedView.uu___is_Pat_Cons))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.pattern{Pat_Cons? _}).
;   (* - Could not prove post-condition *) ~(Pat_Cons? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Pat_Cons__item___0’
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
       (HasType @x0 Tm_refine_1568b2d9001092df78423ad5031cadd0)
       ;; def=FStar.Tactics.NamedView.fsti(74,3-74,11); use=FStar.Tactics.NamedView.fsti(74,3-74,11)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(74,3-74,11); use=FStar.Tactics.NamedView.fsti(74,3-74,11)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Pat_Cons @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Pat_Cons__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Pat_Var (Term) Term)
(declare-fun Tm_refine_5915aca42c70b204fb8abd23a0546bb3 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Pat_Var; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(81,3-81,10); use=FStar.Tactics.NamedView.fsti(81,3-81,10)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Pat_Var @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Pat_Var @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Pat_Var @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Pat_Var))
  :named disc_equation_FStar.Tactics.NamedView.Pat_Var))
; haseq for Tm_refine_5915aca42c70b204fb8abd23a0546bb3
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Pat_Var__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_5915aca42c70b204fb8abd23a0546bb3))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.pattern)))
  :named haseqTm_refine_5915aca42c70b204fb8abd23a0546bb3))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Pat_Var__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(81,3-81,10); use=FStar.Tactics.NamedView.fsti(81,3-81,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_5915aca42c70b204fb8abd23a0546bb3)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.pattern)
      ;; def=FStar.Tactics.NamedView.fsti(81,3-81,10); use=FStar.Tactics.NamedView.fsti(81,3-81,10)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Pat_Var @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_5915aca42c70b204fb8abd23a0546bb3))
    :qid refinement_interpretation_Tm_refine_5915aca42c70b204fb8abd23a0546bb3))
  :named refinement_interpretation_Tm_refine_5915aca42c70b204fb8abd23a0546bb3))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Pat_Var__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_5915aca42c70b204fb8abd23a0546bb3 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_5915aca42c70b204fb8abd23a0546bb3))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Pat_Var; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(81,3-81,10); use=FStar.Tactics.NamedView.fsti(81,3-81,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.pattern)
     (HasType (FStar.Tactics.NamedView.uu___is_Pat_Var @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Pat_Var @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Pat_Var))
  :named typing_FStar.Tactics.NamedView.uu___is_Pat_Var))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.pattern{Pat_Var? _}).
;   (* - Could not prove post-condition *) ~(Pat_Var? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Pat_Var__item___0’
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
       (HasType @x0 Tm_refine_5915aca42c70b204fb8abd23a0546bb3)
       ;; def=FStar.Tactics.NamedView.fsti(81,3-81,10); use=FStar.Tactics.NamedView.fsti(81,3-81,10)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(81,3-81,10); use=FStar.Tactics.NamedView.fsti(81,3-81,10)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Pat_Var @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Pat_Var__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Pat_Dot_Term (Term) Term)
(declare-fun Tm_refine_fd8d0efc3ead3b7a2f2a11433fff8eaa () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(87,3-87,15); use=FStar.Tactics.NamedView.fsti(87,3-87,15)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Pat_Dot_Term @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Pat_Dot_Term @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Pat_Dot_Term @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Pat_Dot_Term))
  :named disc_equation_FStar.Tactics.NamedView.Pat_Dot_Term))
; haseq for Tm_refine_fd8d0efc3ead3b7a2f2a11433fff8eaa
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Pat_Dot_Term__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_fd8d0efc3ead3b7a2f2a11433fff8eaa))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.pattern)))
  :named haseqTm_refine_fd8d0efc3ead3b7a2f2a11433fff8eaa))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Pat_Dot_Term__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(87,3-87,15); use=FStar.Tactics.NamedView.fsti(87,3-87,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_fd8d0efc3ead3b7a2f2a11433fff8eaa)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.pattern)
      ;; def=FStar.Tactics.NamedView.fsti(87,3-87,15); use=FStar.Tactics.NamedView.fsti(87,3-87,15)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Pat_Dot_Term @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_fd8d0efc3ead3b7a2f2a11433fff8eaa))
    :qid refinement_interpretation_Tm_refine_fd8d0efc3ead3b7a2f2a11433fff8eaa))
  :named refinement_interpretation_Tm_refine_fd8d0efc3ead3b7a2f2a11433fff8eaa))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Pat_Dot_Term__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_fd8d0efc3ead3b7a2f2a11433fff8eaa (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_fd8d0efc3ead3b7a2f2a11433fff8eaa))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Pat_Dot_Term; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(87,3-87,15); use=FStar.Tactics.NamedView.fsti(87,3-87,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.pattern)
     (HasType (FStar.Tactics.NamedView.uu___is_Pat_Dot_Term @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Pat_Dot_Term @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Pat_Dot_Term))
  :named typing_FStar.Tactics.NamedView.uu___is_Pat_Dot_Term))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.pattern{Pat_Dot_Term? _}).
;   (* - Could not prove post-condition *) ~(Pat_Dot_Term? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Pat_Dot_Term__item___0’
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
       (HasType @x0 Tm_refine_fd8d0efc3ead3b7a2f2a11433fff8eaa)
       ;; def=FStar.Tactics.NamedView.fsti(87,3-87,15); use=FStar.Tactics.NamedView.fsti(87,3-87,15)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(87,3-87,15); use=FStar.Tactics.NamedView.fsti(87,3-87,15)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Pat_Dot_Term @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Pat_Dot_Term__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.Pervasives.Inl (Universe Universe Term Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inl_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Inl_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Inl_@a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inl_@b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inl_@v (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Inr (Universe Universe Term Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inr_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Inr_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Inr_@a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inr_@b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inr_@v (Term) Term)
; Constructor
(declare-fun
 FStar.Pervasives.Native.Mktuple3
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@2 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_1 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_2 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_3 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_c (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple3 (Universe Universe Universe Term Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple3@tok (Universe Universe Universe) Term)
; Constructor
(declare-fun FStar.Pervasives.either (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.either@tok (Universe Universe) Term)
(declare-fun FStar.Stubs.Reflection.Types.ctx_uvar_and_subst () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Eff (Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Eff_@decrs (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Eff_@eff_args (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Eff_@eff_name (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Eff_@result (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Eff_@us (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_GTotal (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_GTotal_@ret (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Lemma (Term Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Lemma_@_0 (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Lemma_@_1 (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Lemma_@_2 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Total (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Total_@ret (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Mkbv_view (Term Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mkbv_view_@index (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mkbv_view_@ppname (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mkbv_view_@sort (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Equality () Term)
; data constructor proxy: FStar.Stubs.Reflection.V2.Data.Q_Equality
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Equality@tok () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Explicit () Term)
; data constructor proxy: FStar.Stubs.Reflection.V2.Data.Q_Explicit
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Implicit () Term)
; data constructor proxy: FStar.Stubs.Reflection.V2.Data.Q_Implicit
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Meta (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Meta_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.aqualv () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.argv () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.bv_view () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.comp_view () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Mkbinder (Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mkbinder_@attrs (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mkbinder_@ppname (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mkbinder_@qual (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mkbinder_@sort (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mkbinder_@uniq (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Tv_Abs (Term Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_Abs_@b (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_Abs_@body (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Tv_App (Term Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_App_@a (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_App_@hd (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Tv_Arrow (Term Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_Arrow_@b (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_Arrow_@c (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Tv_AscribedC (Term Term Term Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_AscribedC_@c (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_AscribedC_@e (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_AscribedC_@tac (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_AscribedC_@use_eq (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Tv_AscribedT (Term Term Term Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_AscribedT_@e (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_AscribedT_@t (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_AscribedT_@tac (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_AscribedT_@use_eq (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Tv_BVar (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_BVar_@v (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Tv_Const (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_Const_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Tv_FVar (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_FVar_@v (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Tv_Let (Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_Let_@attrs (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_Let_@b (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_Let_@body (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_Let_@def (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_Let_@recf (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Tv_Match (Term Term Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_Match_@brs (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_Match_@ret (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_Match_@scrutinee (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Tv_Refine (Term Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_Refine_@b (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_Refine_@ref (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Tv_Type (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_Type_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Tv_UInst (Term Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_UInst_@us (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_UInst_@v (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Tv_Unknown () Term)
; data constructor proxy: FStar.Tactics.NamedView.Tv_Unknown
(declare-fun FStar.Tactics.NamedView.Tv_Unknown@tok () Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Tv_Unsupp () Term)
; data constructor proxy: FStar.Tactics.NamedView.Tv_Unsupp
(declare-fun FStar.Tactics.NamedView.Tv_Unsupp@tok () Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Tv_Uvar (Term Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_Uvar_@_0 (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_Uvar_@_1 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Tv_Var (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Tv_Var_@v (Term) Term)
(declare-fun FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs (Term) Term)
(declare-fun FStar.Tactics.NamedView.__proj__Mkbinder__item__qual (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.binder () Term)
(declare-fun FStar.Tactics.NamedView.branch () Term)
(declare-fun FStar.Tactics.NamedView.bv () Term)
(declare-fun FStar.Tactics.NamedView.comp () Term)
(declare-fun FStar.Tactics.NamedView.is_simple_binder (Term) Term)
(declare-fun FStar.Tactics.NamedView.match_returns_ascription () Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.named_term_view () Term)
(declare-fun FStar.Tactics.NamedView.simple_binder () Term)
(declare-fun FStar.Tactics.NamedView.uu___is_Tv_Var (Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
(declare-fun Tm_refine_87a3dba5453ef74fda9f0336086dad8a () Term)
(declare-fun Tm_refine_b26ca2aff6a22929fb21b63f378a437f () Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Inl ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 448)
  (=
   __@x0
   (FStar.Pervasives.Inl
    (FStar.Pervasives.Inl_@0 __@x0)
    (FStar.Pervasives.Inl_@1 __@x0)
    (FStar.Pervasives.Inl_@a __@x0)
    (FStar.Pervasives.Inl_@b __@x0)
    (FStar.Pervasives.Inl_@v __@x0)))))
; Discriminator definition
(define-fun is-FStar.Pervasives.Inr ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 453)
  (=
   __@x0
   (FStar.Pervasives.Inr
    (FStar.Pervasives.Inr_@0 __@x0)
    (FStar.Pervasives.Inr_@1 __@x0)
    (FStar.Pervasives.Inr_@a __@x0)
    (FStar.Pervasives.Inr_@b __@x0)
    (FStar.Pervasives.Inr_@v __@x0)))))
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Mktuple3 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 153)
  (=
   __@x0
   (FStar.Pervasives.Native.Mktuple3
    (FStar.Pervasives.Native.Mktuple3_@0 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@1 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@2 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_a __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_b __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_c __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_1 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_2 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_3 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_Eff ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 689)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.C_Eff
    (FStar.Stubs.Reflection.V2.Data.C_Eff_@us __@x0)
    (FStar.Stubs.Reflection.V2.Data.C_Eff_@eff_name __@x0)
    (FStar.Stubs.Reflection.V2.Data.C_Eff_@result __@x0)
    (FStar.Stubs.Reflection.V2.Data.C_Eff_@eff_args __@x0)
    (FStar.Stubs.Reflection.V2.Data.C_Eff_@decrs __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_GTotal ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 679)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.C_GTotal (FStar.Stubs.Reflection.V2.Data.C_GTotal_@ret __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_Lemma ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 684)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.C_Lemma
    (FStar.Stubs.Reflection.V2.Data.C_Lemma_@_0 __@x0)
    (FStar.Stubs.Reflection.V2.Data.C_Lemma_@_1 __@x0)
    (FStar.Stubs.Reflection.V2.Data.C_Lemma_@_2 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_Total ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 674)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.C_Total (FStar.Stubs.Reflection.V2.Data.C_Total_@ret __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Mkbv_view ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 301)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Mkbv_view
    (FStar.Stubs.Reflection.V2.Data.Mkbv_view_@index __@x0)
    (FStar.Stubs.Reflection.V2.Data.Mkbv_view_@sort __@x0)
    (FStar.Stubs.Reflection.V2.Data.Mkbv_view_@ppname __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Q_Equality ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 261) (= __@x0 FStar.Stubs.Reflection.V2.Data.Q_Equality)))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Q_Explicit ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 259) (= __@x0 FStar.Stubs.Reflection.V2.Data.Q_Explicit)))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Q_Implicit ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 257) (= __@x0 FStar.Stubs.Reflection.V2.Data.Q_Implicit)))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Q_Meta ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 263)
  (= __@x0 (FStar.Stubs.Reflection.V2.Data.Q_Meta (FStar.Stubs.Reflection.V2.Data.Q_Meta_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Mkbinder ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 110)
  (=
   __@x0
   (FStar.Tactics.NamedView.Mkbinder
    (FStar.Tactics.NamedView.Mkbinder_@uniq __@x0)
    (FStar.Tactics.NamedView.Mkbinder_@ppname __@x0)
    (FStar.Tactics.NamedView.Mkbinder_@sort __@x0)
    (FStar.Tactics.NamedView.Mkbinder_@qual __@x0)
    (FStar.Tactics.NamedView.Mkbinder_@attrs __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Tv_Abs ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 338)
  (=
   __@x0
   (FStar.Tactics.NamedView.Tv_Abs
    (FStar.Tactics.NamedView.Tv_Abs_@b __@x0)
    (FStar.Tactics.NamedView.Tv_Abs_@body __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Tv_App ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 333)
  (=
   __@x0
   (FStar.Tactics.NamedView.Tv_App
    (FStar.Tactics.NamedView.Tv_App_@hd __@x0)
    (FStar.Tactics.NamedView.Tv_App_@a __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Tv_Arrow ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 343)
  (=
   __@x0
   (FStar.Tactics.NamedView.Tv_Arrow
    (FStar.Tactics.NamedView.Tv_Arrow_@b __@x0)
    (FStar.Tactics.NamedView.Tv_Arrow_@c __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Tv_AscribedC ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 383)
  (=
   __@x0
   (FStar.Tactics.NamedView.Tv_AscribedC
    (FStar.Tactics.NamedView.Tv_AscribedC_@e __@x0)
    (FStar.Tactics.NamedView.Tv_AscribedC_@c __@x0)
    (FStar.Tactics.NamedView.Tv_AscribedC_@tac __@x0)
    (FStar.Tactics.NamedView.Tv_AscribedC_@use_eq __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Tv_AscribedT ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 378)
  (=
   __@x0
   (FStar.Tactics.NamedView.Tv_AscribedT
    (FStar.Tactics.NamedView.Tv_AscribedT_@e __@x0)
    (FStar.Tactics.NamedView.Tv_AscribedT_@t __@x0)
    (FStar.Tactics.NamedView.Tv_AscribedT_@tac __@x0)
    (FStar.Tactics.NamedView.Tv_AscribedT_@use_eq __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Tv_BVar ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 318)
  (= __@x0 (FStar.Tactics.NamedView.Tv_BVar (FStar.Tactics.NamedView.Tv_BVar_@v __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Tv_Const ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 358)
  (= __@x0 (FStar.Tactics.NamedView.Tv_Const (FStar.Tactics.NamedView.Tv_Const_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Tv_FVar ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 323)
  (= __@x0 (FStar.Tactics.NamedView.Tv_FVar (FStar.Tactics.NamedView.Tv_FVar_@v __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Tv_Let ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 368)
  (=
   __@x0
   (FStar.Tactics.NamedView.Tv_Let
    (FStar.Tactics.NamedView.Tv_Let_@recf __@x0)
    (FStar.Tactics.NamedView.Tv_Let_@attrs __@x0)
    (FStar.Tactics.NamedView.Tv_Let_@b __@x0)
    (FStar.Tactics.NamedView.Tv_Let_@def __@x0)
    (FStar.Tactics.NamedView.Tv_Let_@body __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Tv_Match ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 373)
  (=
   __@x0
   (FStar.Tactics.NamedView.Tv_Match
    (FStar.Tactics.NamedView.Tv_Match_@scrutinee __@x0)
    (FStar.Tactics.NamedView.Tv_Match_@ret __@x0)
    (FStar.Tactics.NamedView.Tv_Match_@brs __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Tv_Refine ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 353)
  (=
   __@x0
   (FStar.Tactics.NamedView.Tv_Refine
    (FStar.Tactics.NamedView.Tv_Refine_@b __@x0)
    (FStar.Tactics.NamedView.Tv_Refine_@ref __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Tv_Type ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 348)
  (= __@x0 (FStar.Tactics.NamedView.Tv_Type (FStar.Tactics.NamedView.Tv_Type_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Tv_UInst ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 328)
  (=
   __@x0
   (FStar.Tactics.NamedView.Tv_UInst
    (FStar.Tactics.NamedView.Tv_UInst_@v __@x0)
    (FStar.Tactics.NamedView.Tv_UInst_@us __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Tv_Unknown ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 388) (= __@x0 FStar.Tactics.NamedView.Tv_Unknown)))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Tv_Unsupp ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 390) (= __@x0 FStar.Tactics.NamedView.Tv_Unsupp)))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Tv_Uvar ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 363)
  (=
   __@x0
   (FStar.Tactics.NamedView.Tv_Uvar
    (FStar.Tactics.NamedView.Tv_Uvar_@_0 __@x0)
    (FStar.Tactics.NamedView.Tv_Uvar_@_1 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Tv_Var ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 313)
  (= __@x0 (FStar.Tactics.NamedView.Tv_Var (FStar.Tactics.NamedView.Tv_Var_@v __@x0)))))
; Assumption: FStar.Pervasives.Native.tuple3__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (forall ((@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x3 (Tm_type @u0))
        (HasType @x4 (Tm_type @u1))
        (HasType @x5 (Tm_type @u2))
        (Valid (Prims.hasEq @u0 @x3))
        (Valid (Prims.hasEq @u1 @x4))
        (Valid (Prims.hasEq @u2 @x5)))
       (Valid
        (Prims.hasEq
         (U_max (U_max @u0 @u2) @u1)
         (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))))
      :pattern
       ((Prims.hasEq
         (U_max (U_max @u0 @u2) @u1)
         (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
      :qid assumption_FStar.Pervasives.Native.tuple3__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.tuple3__uu___haseq))
  :named assumption_FStar.Pervasives.Native.tuple3__uu___haseq))
; Assumption: FStar.Pervasives.either__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.either__uu___haseq; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x2 (Tm_type @u0))
        (HasType @x3 (Tm_type @u1))
        (Valid (Prims.hasEq @u0 @x2))
        (Valid (Prims.hasEq @u1 @x3)))
       (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.either @u0 @u1 @x2 @x3))))
      :pattern ((Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.either @u0 @u1 @x2 @x3)))
      :qid assumption_FStar.Pervasives.either__uu___haseq.1))
    :qid assumption_FStar.Pervasives.either__uu___haseq))
  :named assumption_FStar.Pervasives.either__uu___haseq))
; b2t def
;;; Fact-ids: Name Prims.b2t; Namespace Prims
(assert
 (! ;; def=Prims.fst(165,4-165,7); use=Prims.fst(165,4-165,7)
  (forall ((@x0 Term))
   (! (= (Valid (Prims.b2t @x0)) (BoxBool_proj_0 @x0)) :pattern ((Prims.b2t @x0)) :qid b2t_def))
  :named b2t_def))
; b2t typing
;;; Fact-ids: Name Prims.b2t; Namespace Prims
(assert
 (! ;; def=Prims.fst(165,4-165,7); use=Prims.fst(165,4-165,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.b2t @x0) Prims.prop))
    :pattern ((Prims.b2t @x0))
    :qid b2t_typing))
  :named b2t_typing))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 448 (Term_constr_id (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Pervasives.Inl))
  :named constructor_distinct_FStar.Pervasives.Inl))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 453 (Term_constr_id (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Pervasives.Inr))
  :named constructor_distinct_FStar.Pervasives.Inr))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (= 153 (Term_constr_id (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple3))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple3))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 146 (Term_constr_id (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
    :pattern ((FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple3))
  :named constructor_distinct_FStar.Pervasives.Native.tuple3))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 441 (Term_constr_id (FStar.Pervasives.either @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Pervasives.either @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Pervasives.either))
  :named constructor_distinct_FStar.Pervasives.either))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.ctx_uvar_and_subst; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 125 (Term_constr_id FStar.Stubs.Reflection.Types.ctx_uvar_and_subst))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.ctx_uvar_and_subst))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(169,4-169,9); use=FStar.Stubs.Reflection.V2.Data.fsti(169,4-169,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 689 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.C_Eff @x0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Eff @x0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Eff))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Eff))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(167,4-167,12); use=FStar.Stubs.Reflection.V2.Data.fsti(167,4-167,12)
  (forall ((@x0 Term))
   (! (= 679 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.C_GTotal @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_GTotal @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_GTotal))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_GTotal))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(168,4-168,11); use=FStar.Stubs.Reflection.V2.Data.fsti(168,4-168,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 684 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.C_Lemma @x0 @x1 @x2)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Lemma @x0 @x1 @x2))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Lemma))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Lemma))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(166,4-166,11); use=FStar.Stubs.Reflection.V2.Data.fsti(166,4-166,11)
  (forall ((@x0 Term))
   (! (= 674 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.C_Total @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Total @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Total))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Total))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.bv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12); use=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 301 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x0 @x1 @x2)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mkbv_view @x0 @x1 @x2))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Mkbv_view))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Mkbv_view))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 261 (Term_constr_id FStar.Stubs.Reflection.V2.Data.Q_Equality))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Q_Equality))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 259 (Term_constr_id FStar.Stubs.Reflection.V2.Data.Q_Explicit))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Q_Explicit))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 257 (Term_constr_id FStar.Stubs.Reflection.V2.Data.Q_Implicit))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Q_Implicit))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10); use=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10)
  (forall ((@x0 Term))
   (! (= 263 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Q_Meta @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Q_Meta @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Q_Meta))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Q_Meta))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 251 (Term_constr_id FStar.Stubs.Reflection.V2.Data.aqualv))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.aqualv))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.bv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 295 (Term_constr_id FStar.Stubs.Reflection.V2.Data.bv_view))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.bv_view))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 668 (Term_constr_id FStar.Stubs.Reflection.V2.Data.comp_view))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.comp_view))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(38,5-38,11); use=FStar.Tactics.NamedView.fsti(38,5-38,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 110 (Term_constr_id (FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Tactics.NamedView.Mkbinder))
  :named constructor_distinct_FStar.Tactics.NamedView.Mkbinder))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(102,4-102,10); use=FStar.Tactics.NamedView.fsti(102,4-102,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 338 (Term_constr_id (FStar.Tactics.NamedView.Tv_Abs @x0 @x1)))
    :pattern ((FStar.Tactics.NamedView.Tv_Abs @x0 @x1))
    :qid constructor_distinct_FStar.Tactics.NamedView.Tv_Abs))
  :named constructor_distinct_FStar.Tactics.NamedView.Tv_Abs))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(101,4-101,10); use=FStar.Tactics.NamedView.fsti(101,4-101,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 333 (Term_constr_id (FStar.Tactics.NamedView.Tv_App @x0 @x1)))
    :pattern ((FStar.Tactics.NamedView.Tv_App @x0 @x1))
    :qid constructor_distinct_FStar.Tactics.NamedView.Tv_App))
  :named constructor_distinct_FStar.Tactics.NamedView.Tv_App))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(103,4-103,12); use=FStar.Tactics.NamedView.fsti(103,4-103,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 343 (Term_constr_id (FStar.Tactics.NamedView.Tv_Arrow @x0 @x1)))
    :pattern ((FStar.Tactics.NamedView.Tv_Arrow @x0 @x1))
    :qid constructor_distinct_FStar.Tactics.NamedView.Tv_Arrow))
  :named constructor_distinct_FStar.Tactics.NamedView.Tv_Arrow))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(111,4-111,16); use=FStar.Tactics.NamedView.fsti(111,4-111,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 383 (Term_constr_id (FStar.Tactics.NamedView.Tv_AscribedC @x0 @x1 @x2 @x3)))
    :pattern ((FStar.Tactics.NamedView.Tv_AscribedC @x0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.Tactics.NamedView.Tv_AscribedC))
  :named constructor_distinct_FStar.Tactics.NamedView.Tv_AscribedC))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(110,4-110,16); use=FStar.Tactics.NamedView.fsti(110,4-110,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 378 (Term_constr_id (FStar.Tactics.NamedView.Tv_AscribedT @x0 @x1 @x2 @x3)))
    :pattern ((FStar.Tactics.NamedView.Tv_AscribedT @x0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.Tactics.NamedView.Tv_AscribedT))
  :named constructor_distinct_FStar.Tactics.NamedView.Tv_AscribedT))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(98,4-98,11); use=FStar.Tactics.NamedView.fsti(98,4-98,11)
  (forall ((@x0 Term))
   (! (= 318 (Term_constr_id (FStar.Tactics.NamedView.Tv_BVar @x0)))
    :pattern ((FStar.Tactics.NamedView.Tv_BVar @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Tv_BVar))
  :named constructor_distinct_FStar.Tactics.NamedView.Tv_BVar))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(106,4-106,12); use=FStar.Tactics.NamedView.fsti(106,4-106,12)
  (forall ((@x0 Term))
   (! (= 358 (Term_constr_id (FStar.Tactics.NamedView.Tv_Const @x0)))
    :pattern ((FStar.Tactics.NamedView.Tv_Const @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Tv_Const))
  :named constructor_distinct_FStar.Tactics.NamedView.Tv_Const))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(99,4-99,11); use=FStar.Tactics.NamedView.fsti(99,4-99,11)
  (forall ((@x0 Term))
   (! (= 323 (Term_constr_id (FStar.Tactics.NamedView.Tv_FVar @x0)))
    :pattern ((FStar.Tactics.NamedView.Tv_FVar @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Tv_FVar))
  :named constructor_distinct_FStar.Tactics.NamedView.Tv_FVar))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,4-108,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 368 (Term_constr_id (FStar.Tactics.NamedView.Tv_Let @x0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.Tactics.NamedView.Tv_Let @x0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Tactics.NamedView.Tv_Let))
  :named constructor_distinct_FStar.Tactics.NamedView.Tv_Let))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(109,4-109,12); use=FStar.Tactics.NamedView.fsti(109,4-109,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 373 (Term_constr_id (FStar.Tactics.NamedView.Tv_Match @x0 @x1 @x2)))
    :pattern ((FStar.Tactics.NamedView.Tv_Match @x0 @x1 @x2))
    :qid constructor_distinct_FStar.Tactics.NamedView.Tv_Match))
  :named constructor_distinct_FStar.Tactics.NamedView.Tv_Match))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(105,4-105,13); use=FStar.Tactics.NamedView.fsti(105,4-105,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 353 (Term_constr_id (FStar.Tactics.NamedView.Tv_Refine @x0 @x1)))
    :pattern ((FStar.Tactics.NamedView.Tv_Refine @x0 @x1))
    :qid constructor_distinct_FStar.Tactics.NamedView.Tv_Refine))
  :named constructor_distinct_FStar.Tactics.NamedView.Tv_Refine))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(104,4-104,11); use=FStar.Tactics.NamedView.fsti(104,4-104,11)
  (forall ((@x0 Term))
   (! (= 348 (Term_constr_id (FStar.Tactics.NamedView.Tv_Type @x0)))
    :pattern ((FStar.Tactics.NamedView.Tv_Type @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Tv_Type))
  :named constructor_distinct_FStar.Tactics.NamedView.Tv_Type))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(100,4-100,12); use=FStar.Tactics.NamedView.fsti(100,4-100,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 328 (Term_constr_id (FStar.Tactics.NamedView.Tv_UInst @x0 @x1)))
    :pattern ((FStar.Tactics.NamedView.Tv_UInst @x0 @x1))
    :qid constructor_distinct_FStar.Tactics.NamedView.Tv_UInst))
  :named constructor_distinct_FStar.Tactics.NamedView.Tv_UInst))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! (= 388 (Term_constr_id FStar.Tactics.NamedView.Tv_Unknown))
  :named constructor_distinct_FStar.Tactics.NamedView.Tv_Unknown))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! (= 390 (Term_constr_id FStar.Tactics.NamedView.Tv_Unsupp))
  :named constructor_distinct_FStar.Tactics.NamedView.Tv_Unsupp))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(107,4-107,11); use=FStar.Tactics.NamedView.fsti(107,4-107,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 363 (Term_constr_id (FStar.Tactics.NamedView.Tv_Uvar @x0 @x1)))
    :pattern ((FStar.Tactics.NamedView.Tv_Uvar @x0 @x1))
    :qid constructor_distinct_FStar.Tactics.NamedView.Tv_Uvar))
  :named constructor_distinct_FStar.Tactics.NamedView.Tv_Uvar))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(97,4-97,10); use=FStar.Tactics.NamedView.fsti(97,4-97,10)
  (forall ((@x0 Term))
   (! (= 313 (Term_constr_id (FStar.Tactics.NamedView.Tv_Var @x0)))
    :pattern ((FStar.Tactics.NamedView.Tv_Var @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Tv_Var))
  :named constructor_distinct_FStar.Tactics.NamedView.Tv_Var))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! (= 104 (Term_constr_id FStar.Tactics.NamedView.binder))
  :named constructor_distinct_FStar.Tactics.NamedView.binder))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! (= 307 (Term_constr_id FStar.Tactics.NamedView.named_term_view))
  :named constructor_distinct_FStar.Tactics.NamedView.named_term_view))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x6)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid data_elim_FStar.Pervasives.Inl))
  :named data_elim_FStar.Pervasives.Inl))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x7)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid data_elim_FStar.Pervasives.Inr))
  :named data_elim_FStar.Pervasives.Inr))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Fuel)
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
     (@x11 Term)
     (@x12 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12))
     (and
      (HasTypeFuel @u0 @x10 (Tm_type @u1))
      (HasTypeFuel @u0 @x11 (Tm_type @u2))
      (HasTypeFuel @u0 @x12 (Tm_type @u3))
      (HasTypeFuel @u0 @x7 @x10)
      (HasTypeFuel @u0 @x8 @x11)
      (HasTypeFuel @u0 @x9 @x12)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12)))
    :qid data_elim_FStar.Pervasives.Native.Mktuple3))
  :named data_elim_FStar.Pervasives.Native.Mktuple3))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(169,4-169,9); use=FStar.Stubs.Reflection.V2.Data.fsti(169,4-169,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Eff @x1 @x2 @x3 @x4 @x5)
      FStar.Stubs.Reflection.V2.Data.comp_view)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.universes)
      (HasTypeFuel @u0 @x2 (FStar.Stubs.Reflection.Types.name Dummy_value))
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel @u0 @x4 (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv))
      (HasTypeFuel @u0 @x5 (Prims.list U_zero FStar.Stubs.Reflection.Types.term))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Eff @x1 @x2 @x3 @x4 @x5)
       FStar.Stubs.Reflection.V2.Data.comp_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.C_Eff))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.C_Eff))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(167,4-167,12); use=FStar.Stubs.Reflection.V2.Data.fsti(167,4-167,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_GTotal @x1)
      FStar.Stubs.Reflection.V2.Data.comp_view)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.typ))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_GTotal @x1)
       FStar.Stubs.Reflection.V2.Data.comp_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.C_GTotal))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.C_GTotal))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(168,4-168,11); use=FStar.Stubs.Reflection.V2.Data.fsti(168,4-168,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Lemma @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.comp_view)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.Types.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Lemma @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.comp_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.C_Lemma))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.C_Lemma))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(166,4-166,11); use=FStar.Stubs.Reflection.V2.Data.fsti(166,4-166,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Total @x1)
      FStar.Stubs.Reflection.V2.Data.comp_view)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.typ))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Total @x1)
       FStar.Stubs.Reflection.V2.Data.comp_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.C_Total))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.C_Total))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.bv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12); use=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.bv_view)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (HasTypeFuel @u0 @x2 (FStar.Sealed.sealed U_zero FStar.Stubs.Reflection.Types.typ))
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.V2.Data.ppname_t)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.bv_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Mkbv_view))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Mkbv_view))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10); use=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Q_Meta @x1)
      FStar.Stubs.Reflection.V2.Data.aqualv)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.term))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Q_Meta @x1)
       FStar.Stubs.Reflection.V2.Data.aqualv))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Q_Meta))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Q_Meta))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(38,5-38,11); use=FStar.Tactics.NamedView.fsti(38,5-38,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)
      FStar.Tactics.NamedView.binder)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.V2.Data.ppname_t)
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.Types.typ)
      (HasTypeFuel @u0 @x4 FStar.Stubs.Reflection.V2.Data.aqualv)
      (HasTypeFuel @u0 @x5 (Prims.list U_zero FStar.Tactics.NamedView.term))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)
       FStar.Tactics.NamedView.binder))
    :qid data_elim_FStar.Tactics.NamedView.Mkbinder))
  :named data_elim_FStar.Tactics.NamedView.Mkbinder))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(102,4-102,10); use=FStar.Tactics.NamedView.fsti(102,4-102,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_Abs @x1 @x2)
      FStar.Tactics.NamedView.named_term_view)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.binder)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_Abs @x1 @x2)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_elim_FStar.Tactics.NamedView.Tv_Abs))
  :named data_elim_FStar.Tactics.NamedView.Tv_Abs))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(101,4-101,10); use=FStar.Tactics.NamedView.fsti(101,4-101,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_App @x1 @x2)
      FStar.Tactics.NamedView.named_term_view)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.V2.Data.argv)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_App @x1 @x2)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_elim_FStar.Tactics.NamedView.Tv_App))
  :named data_elim_FStar.Tactics.NamedView.Tv_App))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(103,4-103,12); use=FStar.Tactics.NamedView.fsti(103,4-103,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_Arrow @x1 @x2)
      FStar.Tactics.NamedView.named_term_view)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.binder)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.comp)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_Arrow @x1 @x2)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_elim_FStar.Tactics.NamedView.Tv_Arrow))
  :named data_elim_FStar.Tactics.NamedView.Tv_Arrow))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(111,4-111,16); use=FStar.Tactics.NamedView.fsti(111,4-111,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_AscribedC @x1 @x2 @x3 @x4)
      FStar.Tactics.NamedView.named_term_view)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.comp)
      (HasTypeFuel @u0 @x3 (FStar.Pervasives.Native.option U_zero FStar.Tactics.NamedView.term))
      (HasTypeFuel @u0 @x4 Prims.bool)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_AscribedC @x1 @x2 @x3 @x4)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_elim_FStar.Tactics.NamedView.Tv_AscribedC))
  :named data_elim_FStar.Tactics.NamedView.Tv_AscribedC))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(110,4-110,16); use=FStar.Tactics.NamedView.fsti(110,4-110,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_AscribedT @x1 @x2 @x3 @x4)
      FStar.Tactics.NamedView.named_term_view)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x3 (FStar.Pervasives.Native.option U_zero FStar.Tactics.NamedView.term))
      (HasTypeFuel @u0 @x4 Prims.bool)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_AscribedT @x1 @x2 @x3 @x4)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_elim_FStar.Tactics.NamedView.Tv_AscribedT))
  :named data_elim_FStar.Tactics.NamedView.Tv_AscribedT))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(98,4-98,11); use=FStar.Tactics.NamedView.fsti(98,4-98,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_BVar @x1)
      FStar.Tactics.NamedView.named_term_view)
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.bv))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_BVar @x1)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_elim_FStar.Tactics.NamedView.Tv_BVar))
  :named data_elim_FStar.Tactics.NamedView.Tv_BVar))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(106,4-106,12); use=FStar.Tactics.NamedView.fsti(106,4-106,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_Const @x1)
      FStar.Tactics.NamedView.named_term_view)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.vconst))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_Const @x1)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_elim_FStar.Tactics.NamedView.Tv_Const))
  :named data_elim_FStar.Tactics.NamedView.Tv_Const))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(99,4-99,11); use=FStar.Tactics.NamedView.fsti(99,4-99,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_FVar @x1)
      FStar.Tactics.NamedView.named_term_view)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.fv))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_FVar @x1)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_elim_FStar.Tactics.NamedView.Tv_FVar))
  :named data_elim_FStar.Tactics.NamedView.Tv_FVar))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,4-108,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_Let @x1 @x2 @x3 @x4 @x5)
      FStar.Tactics.NamedView.named_term_view)
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      (HasTypeFuel @u0 @x2 (Prims.list U_zero FStar.Tactics.NamedView.term))
      (HasTypeFuel @u0 @x3 FStar.Tactics.NamedView.simple_binder)
      (HasTypeFuel @u0 @x4 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x5 FStar.Tactics.NamedView.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_Let @x1 @x2 @x3 @x4 @x5)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_elim_FStar.Tactics.NamedView.Tv_Let))
  :named data_elim_FStar.Tactics.NamedView.Tv_Let))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(109,4-109,12); use=FStar.Tactics.NamedView.fsti(109,4-109,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_Match @x1 @x2 @x3)
      FStar.Tactics.NamedView.named_term_view)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
      (HasTypeFuel
       @u0
       @x2
       (FStar.Pervasives.Native.option U_zero FStar.Tactics.NamedView.match_returns_ascription))
      (HasTypeFuel @u0 @x3 (Prims.list U_zero FStar.Tactics.NamedView.branch))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_Match @x1 @x2 @x3)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_elim_FStar.Tactics.NamedView.Tv_Match))
  :named data_elim_FStar.Tactics.NamedView.Tv_Match))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(105,4-105,13); use=FStar.Tactics.NamedView.fsti(105,4-105,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_Refine @x1 @x2)
      FStar.Tactics.NamedView.named_term_view)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.simple_binder)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_Refine @x1 @x2)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_elim_FStar.Tactics.NamedView.Tv_Refine))
  :named data_elim_FStar.Tactics.NamedView.Tv_Refine))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(104,4-104,11); use=FStar.Tactics.NamedView.fsti(104,4-104,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_Type @x1)
      FStar.Tactics.NamedView.named_term_view)
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.universe))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_Type @x1)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_elim_FStar.Tactics.NamedView.Tv_Type))
  :named data_elim_FStar.Tactics.NamedView.Tv_Type))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(100,4-100,12); use=FStar.Tactics.NamedView.fsti(100,4-100,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_UInst @x1 @x2)
      FStar.Tactics.NamedView.named_term_view)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.fv)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.V2.Data.universes)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_UInst @x1 @x2)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_elim_FStar.Tactics.NamedView.Tv_UInst))
  :named data_elim_FStar.Tactics.NamedView.Tv_UInst))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(107,4-107,11); use=FStar.Tactics.NamedView.fsti(107,4-107,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_Uvar @x1 @x2)
      FStar.Tactics.NamedView.named_term_view)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.ctx_uvar_and_subst)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_Uvar @x1 @x2)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_elim_FStar.Tactics.NamedView.Tv_Uvar))
  :named data_elim_FStar.Tactics.NamedView.Tv_Uvar))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(97,4-97,10); use=FStar.Tactics.NamedView.fsti(97,4-97,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_Var @x1)
      FStar.Tactics.NamedView.named_term_view)
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.namedv))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_Var @x1)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_elim_FStar.Tactics.NamedView.Tv_Var))
  :named data_elim_FStar.Tactics.NamedView.Tv_Var))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x3))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Pervasives.Inl@tok))
  :named data_typing_intro_FStar.Pervasives.Inl@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x4))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Pervasives.Inr@tok))
  :named data_typing_intro_FStar.Pervasives.Inr@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x4 (Tm_type @u1))
      (HasTypeFuel @u0 @x5 (Tm_type @u2))
      (HasTypeFuel @u0 @x6 (Tm_type @u3))
      (HasTypeFuel @u0 @x7 @x4)
      (HasTypeFuel @u0 @x8 @x5)
      (HasTypeFuel @u0 @x9 @x6))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x4 @x5 @x6)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x4 @x5 @x6)))
    :qid data_typing_intro_FStar.Pervasives.Native.Mktuple3@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Mktuple3@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(169,4-169,9); use=FStar.Stubs.Reflection.V2.Data.fsti(169,4-169,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.universes)
      (HasTypeFuel @u0 @x2 (FStar.Stubs.Reflection.Types.name Dummy_value))
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel @u0 @x4 (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv))
      (HasTypeFuel @u0 @x5 (Prims.list U_zero FStar.Stubs.Reflection.Types.term)))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.C_Eff @x1 @x2 @x3 @x4 @x5)
      FStar.Stubs.Reflection.V2.Data.comp_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.C_Eff @x1 @x2 @x3 @x4 @x5)
       FStar.Stubs.Reflection.V2.Data.comp_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Eff@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Eff@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(167,4-167,12); use=FStar.Stubs.Reflection.V2.Data.fsti(167,4-167,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.typ)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.C_GTotal @x1)
      FStar.Stubs.Reflection.V2.Data.comp_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.C_GTotal @x1)
       FStar.Stubs.Reflection.V2.Data.comp_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_GTotal@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_GTotal@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(168,4-168,11); use=FStar.Stubs.Reflection.V2.Data.fsti(168,4-168,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.Types.term))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.C_Lemma @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.comp_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.C_Lemma @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.comp_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Lemma@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Lemma@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(166,4-166,11); use=FStar.Stubs.Reflection.V2.Data.fsti(166,4-166,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.typ)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.C_Total @x1)
      FStar.Stubs.Reflection.V2.Data.comp_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.C_Total @x1)
       FStar.Stubs.Reflection.V2.Data.comp_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Total@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Total@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.bv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12); use=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (HasTypeFuel @u0 @x2 (FStar.Sealed.sealed U_zero FStar.Stubs.Reflection.Types.typ))
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.V2.Data.ppname_t))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.bv_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.bv_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Mkbv_view@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Mkbv_view@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(80,4-80,14); use=FStar.Stubs.Reflection.V2.Data.fsti(80,4-80,14)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel
     @u0
     FStar.Stubs.Reflection.V2.Data.Q_Equality
     FStar.Stubs.Reflection.V2.Data.aqualv)
    :pattern
     ((HasTypeFuel
       @u0
       FStar.Stubs.Reflection.V2.Data.Q_Equality
       FStar.Stubs.Reflection.V2.Data.aqualv))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Equality@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Equality@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(79,4-79,14); use=FStar.Stubs.Reflection.V2.Data.fsti(79,4-79,14)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel
     @u0
     FStar.Stubs.Reflection.V2.Data.Q_Explicit
     FStar.Stubs.Reflection.V2.Data.aqualv)
    :pattern
     ((HasTypeFuel
       @u0
       FStar.Stubs.Reflection.V2.Data.Q_Explicit
       FStar.Stubs.Reflection.V2.Data.aqualv))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(78,4-78,14); use=FStar.Stubs.Reflection.V2.Data.fsti(78,4-78,14)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel
     @u0
     FStar.Stubs.Reflection.V2.Data.Q_Implicit
     FStar.Stubs.Reflection.V2.Data.aqualv)
    :pattern
     ((HasTypeFuel
       @u0
       FStar.Stubs.Reflection.V2.Data.Q_Implicit
       FStar.Stubs.Reflection.V2.Data.aqualv))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10); use=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.term)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Q_Meta @x1)
      FStar.Stubs.Reflection.V2.Data.aqualv))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Q_Meta @x1)
       FStar.Stubs.Reflection.V2.Data.aqualv))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Meta@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Meta@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(38,5-38,11); use=FStar.Tactics.NamedView.fsti(38,5-38,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.V2.Data.ppname_t)
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.Types.typ)
      (HasTypeFuel @u0 @x4 FStar.Stubs.Reflection.V2.Data.aqualv)
      (HasTypeFuel @u0 @x5 (Prims.list U_zero FStar.Tactics.NamedView.term)))
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)
      FStar.Tactics.NamedView.binder))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)
       FStar.Tactics.NamedView.binder))
    :qid data_typing_intro_FStar.Tactics.NamedView.Mkbinder@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Mkbinder@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(102,4-102,10); use=FStar.Tactics.NamedView.fsti(102,4-102,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.binder)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.term))
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Tv_Abs @x1 @x2)
      FStar.Tactics.NamedView.named_term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Tv_Abs @x1 @x2)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Tv_Abs@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Tv_Abs@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(101,4-101,10); use=FStar.Tactics.NamedView.fsti(101,4-101,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.V2.Data.argv))
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Tv_App @x1 @x2)
      FStar.Tactics.NamedView.named_term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Tv_App @x1 @x2)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Tv_App@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Tv_App@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(103,4-103,12); use=FStar.Tactics.NamedView.fsti(103,4-103,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.binder)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.comp))
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Tv_Arrow @x1 @x2)
      FStar.Tactics.NamedView.named_term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Tv_Arrow @x1 @x2)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Tv_Arrow@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Tv_Arrow@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(111,4-111,16); use=FStar.Tactics.NamedView.fsti(111,4-111,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.comp)
      (HasTypeFuel @u0 @x3 (FStar.Pervasives.Native.option U_zero FStar.Tactics.NamedView.term))
      (HasTypeFuel @u0 @x4 Prims.bool))
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Tv_AscribedC @x1 @x2 @x3 @x4)
      FStar.Tactics.NamedView.named_term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Tv_AscribedC @x1 @x2 @x3 @x4)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Tv_AscribedC@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Tv_AscribedC@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(110,4-110,16); use=FStar.Tactics.NamedView.fsti(110,4-110,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x3 (FStar.Pervasives.Native.option U_zero FStar.Tactics.NamedView.term))
      (HasTypeFuel @u0 @x4 Prims.bool))
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Tv_AscribedT @x1 @x2 @x3 @x4)
      FStar.Tactics.NamedView.named_term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Tv_AscribedT @x1 @x2 @x3 @x4)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Tv_AscribedT@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Tv_AscribedT@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(98,4-98,11); use=FStar.Tactics.NamedView.fsti(98,4-98,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.bv)
     (HasTypeFuel @u0 (FStar.Tactics.NamedView.Tv_BVar @x1) FStar.Tactics.NamedView.named_term_view))
    :pattern
     ((HasTypeFuel @u0 (FStar.Tactics.NamedView.Tv_BVar @x1) FStar.Tactics.NamedView.named_term_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Tv_BVar@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Tv_BVar@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(106,4-106,12); use=FStar.Tactics.NamedView.fsti(106,4-106,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.vconst)
     (HasTypeFuel @u0 (FStar.Tactics.NamedView.Tv_Const @x1) FStar.Tactics.NamedView.named_term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Tv_Const @x1)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Tv_Const@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Tv_Const@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(99,4-99,11); use=FStar.Tactics.NamedView.fsti(99,4-99,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.fv)
     (HasTypeFuel @u0 (FStar.Tactics.NamedView.Tv_FVar @x1) FStar.Tactics.NamedView.named_term_view))
    :pattern
     ((HasTypeFuel @u0 (FStar.Tactics.NamedView.Tv_FVar @x1) FStar.Tactics.NamedView.named_term_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Tv_FVar@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Tv_FVar@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,4-108,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      (HasTypeFuel @u0 @x2 (Prims.list U_zero FStar.Tactics.NamedView.term))
      (HasTypeFuel @u0 @x3 FStar.Tactics.NamedView.simple_binder)
      (HasTypeFuel @u0 @x4 FStar.Tactics.NamedView.term)
      (HasTypeFuel @u0 @x5 FStar.Tactics.NamedView.term))
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Tv_Let @x1 @x2 @x3 @x4 @x5)
      FStar.Tactics.NamedView.named_term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Tv_Let @x1 @x2 @x3 @x4 @x5)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Tv_Let@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Tv_Let@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(109,4-109,12); use=FStar.Tactics.NamedView.fsti(109,4-109,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
      (HasTypeFuel
       @u0
       @x2
       (FStar.Pervasives.Native.option U_zero FStar.Tactics.NamedView.match_returns_ascription))
      (HasTypeFuel @u0 @x3 (Prims.list U_zero FStar.Tactics.NamedView.branch)))
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Tv_Match @x1 @x2 @x3)
      FStar.Tactics.NamedView.named_term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Tv_Match @x1 @x2 @x3)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Tv_Match@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Tv_Match@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(105,4-105,13); use=FStar.Tactics.NamedView.fsti(105,4-105,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.simple_binder)
      (HasTypeFuel @u0 @x2 FStar.Tactics.NamedView.term))
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Tv_Refine @x1 @x2)
      FStar.Tactics.NamedView.named_term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Tv_Refine @x1 @x2)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Tv_Refine@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Tv_Refine@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(104,4-104,11); use=FStar.Tactics.NamedView.fsti(104,4-104,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.universe)
     (HasTypeFuel @u0 (FStar.Tactics.NamedView.Tv_Type @x1) FStar.Tactics.NamedView.named_term_view))
    :pattern
     ((HasTypeFuel @u0 (FStar.Tactics.NamedView.Tv_Type @x1) FStar.Tactics.NamedView.named_term_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Tv_Type@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Tv_Type@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(100,4-100,12); use=FStar.Tactics.NamedView.fsti(100,4-100,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.fv)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.V2.Data.universes))
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Tv_UInst @x1 @x2)
      FStar.Tactics.NamedView.named_term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Tv_UInst @x1 @x2)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Tv_UInst@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Tv_UInst@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(112,4-112,14); use=FStar.Tactics.NamedView.fsti(112,4-112,14)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Tactics.NamedView.Tv_Unknown FStar.Tactics.NamedView.named_term_view)
    :pattern
     ((HasTypeFuel @u0 FStar.Tactics.NamedView.Tv_Unknown FStar.Tactics.NamedView.named_term_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Tv_Unknown@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Tv_Unknown@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(113,4-113,13); use=FStar.Tactics.NamedView.fsti(113,4-113,13)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Tactics.NamedView.Tv_Unsupp FStar.Tactics.NamedView.named_term_view)
    :pattern
     ((HasTypeFuel @u0 FStar.Tactics.NamedView.Tv_Unsupp FStar.Tactics.NamedView.named_term_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Tv_Unsupp@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Tv_Unsupp@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(107,4-107,11); use=FStar.Tactics.NamedView.fsti(107,4-107,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.ctx_uvar_and_subst))
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Tv_Uvar @x1 @x2)
      FStar.Tactics.NamedView.named_term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Tv_Uvar @x1 @x2)
       FStar.Tactics.NamedView.named_term_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Tv_Uvar@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Tv_Uvar@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(97,4-97,10); use=FStar.Tactics.NamedView.fsti(97,4-97,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.namedv)
     (HasTypeFuel @u0 (FStar.Tactics.NamedView.Tv_Var @x1) FStar.Tactics.NamedView.named_term_view))
    :pattern
     ((HasTypeFuel @u0 (FStar.Tactics.NamedView.Tv_Var @x1) FStar.Tactics.NamedView.named_term_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Tv_Var@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Tv_Var@tok))
; Equation for FStar.Tactics.NamedView.is_simple_binder
;;; Fact-ids: Name FStar.Tactics.NamedView.is_simple_binder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(48,4-48,20); use=FStar.Tactics.NamedView.fsti(48,4-48,20)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.is_simple_binder @x0)
     (Prims.l_and
      (Prims.b2t
       (FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit
        (FStar.Tactics.NamedView.__proj__Mkbinder__item__qual @x0)))
      (Prims.b2t
       (Prims.uu___is_Nil
        U_zero
        FStar.Tactics.NamedView.term
        (FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs @x0)))))
    :pattern ((FStar.Tactics.NamedView.is_simple_binder @x0))
    :qid defn_equation_FStar.Tactics.NamedView.is_simple_binder))
  :named defn_equation_FStar.Tactics.NamedView.is_simple_binder))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(79,4-79,14); use=FStar.Stubs.Reflection.V2.Data.fsti(79,4-79,14)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.Q_Explicit @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.Q_Explicit))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.Q_Explicit))
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_Var; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(97,4-97,10); use=FStar.Tactics.NamedView.fsti(97,4-97,10)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Tv_Var @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Tv_Var @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_Var @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Tv_Var))
  :named disc_equation_FStar.Tactics.NamedView.Tv_Var))
; Discriminator equation
;;; Fact-ids: Name Prims.uu___is_Nil; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Nil @u0 @x1 @x2) (BoxBool (is-Prims.Nil @x2)))
    :pattern ((Prims.uu___is_Nil @u0 @x1 @x2))
    :qid disc_equation_Prims.Nil))
  :named disc_equation_Prims.Nil))
; equality for proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.Q_Equality@tok FStar.Stubs.Reflection.V2.Data.Q_Equality)
  :named equality_tok_FStar.Stubs.Reflection.V2.Data.Q_Equality@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok FStar.Stubs.Reflection.V2.Data.Q_Explicit)
  :named equality_tok_FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok FStar.Stubs.Reflection.V2.Data.Q_Implicit)
  :named equality_tok_FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.Tv_Unknown@tok FStar.Tactics.NamedView.Tv_Unknown)
  :named equality_tok_FStar.Tactics.NamedView.Tv_Unknown@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.Tv_Unsupp@tok FStar.Tactics.NamedView.Tv_Unsupp)
  :named equality_tok_FStar.Tactics.NamedView.Tv_Unsupp@tok))
; Equation for FStar.Stubs.Reflection.V2.Data.argv
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.argv; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (=
   FStar.Stubs.Reflection.V2.Data.argv
   (FStar.Pervasives.Native.tuple2
    U_zero
    U_zero
    FStar.Stubs.Reflection.Types.term
    FStar.Stubs.Reflection.V2.Data.aqualv))
  :named equation_FStar.Stubs.Reflection.V2.Data.argv))
; Equation for FStar.Tactics.NamedView.branch
;;; Fact-ids: Name FStar.Tactics.NamedView.branch; Namespace FStar.Tactics.NamedView
(assert
 (! (=
   FStar.Tactics.NamedView.branch
   (FStar.Pervasives.Native.tuple2
    U_zero
    U_zero
    FStar.Tactics.NamedView.pattern
    FStar.Tactics.NamedView.term))
  :named equation_FStar.Tactics.NamedView.branch))
; Equation for FStar.Tactics.NamedView.bv
;;; Fact-ids: Name FStar.Tactics.NamedView.bv; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.bv FStar.Stubs.Reflection.V2.Data.bv_view)
  :named equation_FStar.Tactics.NamedView.bv))
; Equation for FStar.Tactics.NamedView.comp
;;; Fact-ids: Name FStar.Tactics.NamedView.comp; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.comp FStar.Stubs.Reflection.V2.Data.comp_view)
  :named equation_FStar.Tactics.NamedView.comp))
; Equation for FStar.Tactics.NamedView.is_simple_binder
;;; Fact-ids: Name FStar.Tactics.NamedView.is_simple_binder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(48,4-48,20); use=FStar.Tactics.NamedView.fsti(48,4-48,20)
  (forall ((@x0 Term))
   (! (=
     (Valid (FStar.Tactics.NamedView.is_simple_binder @x0))
     ;; def=FStar.Tactics.NamedView.fsti(48,34-48,68); use=FStar.Tactics.NamedView.fsti(48,34-48,68)
     (and
      ;; def=FStar.Tactics.NamedView.fsti(48,34-48,52); use=FStar.Tactics.NamedView.fsti(48,34-48,52)
      (BoxBool_proj_0
       (FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit
        (FStar.Tactics.NamedView.__proj__Mkbinder__item__qual @x0)))
      ;; def=FStar.Tactics.NamedView.fsti(48,56-48,68); use=FStar.Tactics.NamedView.fsti(48,56-48,68)
      (BoxBool_proj_0
       (Prims.uu___is_Nil
        U_zero
        FStar.Tactics.NamedView.term
        (FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs @x0)))))
    :pattern ((FStar.Tactics.NamedView.is_simple_binder @x0))
    :qid equation_FStar.Tactics.NamedView.is_simple_binder))
  :named equation_FStar.Tactics.NamedView.is_simple_binder))
; Equation for FStar.Tactics.NamedView.match_returns_ascription
;;; Fact-ids: Name FStar.Tactics.NamedView.match_returns_ascription; Namespace FStar.Tactics.NamedView
(assert
 (! (=
   FStar.Tactics.NamedView.match_returns_ascription
   (FStar.Pervasives.Native.tuple2
    U_zero
    U_zero
    FStar.Tactics.NamedView.binder
    (FStar.Pervasives.Native.tuple3
     U_zero
     U_zero
     U_zero
     (FStar.Pervasives.either
      U_zero
      U_zero
      FStar.Tactics.NamedView.term
      FStar.Tactics.NamedView.comp)
     (FStar.Pervasives.Native.option U_zero FStar.Tactics.NamedView.term)
     Prims.bool)))
  :named equation_FStar.Tactics.NamedView.match_returns_ascription))
; Equation for FStar.Tactics.NamedView.simple_binder
;;; Fact-ids: Name FStar.Tactics.NamedView.simple_binder; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.simple_binder Tm_refine_b26ca2aff6a22929fb21b63f378a437f)
  :named equation_FStar.Tactics.NamedView.simple_binder))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (= 147 (Term_constr_id (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2)))
    :pattern ((FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
    :qid fresh_token_FStar.Pervasives.Native.tuple3@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple3@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 442 (Term_constr_id (FStar.Pervasives.either@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.either@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.either@tok))
  :named fresh_token_FStar.Pervasives.either@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple3 @u2 @u3 @u4 @x5 @x6 @x7))
     (and
      (is-FStar.Pervasives.Native.Mktuple3 @x1)
      (= @u2 (FStar.Pervasives.Native.Mktuple3_@0 @x1))
      (= @u3 (FStar.Pervasives.Native.Mktuple3_@1 @x1))
      (= @u4 (FStar.Pervasives.Native.Mktuple3_@2 @x1))
      (= @x5 (FStar.Pervasives.Native.Mktuple3_@_a @x1))
      (= @x6 (FStar.Pervasives.Native.Mktuple3_@_b @x1))
      (= @x7 (FStar.Pervasives.Native.Mktuple3_@_c @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple3 @u2 @u3 @u4 @x5 @x6 @x7)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.tuple3))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.tuple3))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.either @u2 @u3 @x4 @x5))
     (or
      (and
       (is-FStar.Pervasives.Inl @x1)
       (= @u2 (FStar.Pervasives.Inl_@0 @x1))
       (= @u3 (FStar.Pervasives.Inl_@1 @x1))
       (= @x4 (FStar.Pervasives.Inl_@a @x1))
       (= @x5 (FStar.Pervasives.Inl_@b @x1)))
      (and
       (is-FStar.Pervasives.Inr @x1)
       (= @u2 (FStar.Pervasives.Inr_@0 @x1))
       (= @u3 (FStar.Pervasives.Inr_@1 @x1))
       (= @x4 (FStar.Pervasives.Inr_@a @x1))
       (= @x5 (FStar.Pervasives.Inr_@b @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.either @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.Pervasives.either))
  :named fuel_guarded_inversion_FStar.Pervasives.either))
; inversion axiom
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(77,5-77,11); use=FStar.Stubs.Reflection.V2.Data.fsti(77,5-77,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Stubs.Reflection.V2.Data.aqualv)
     (or
      (is-FStar.Stubs.Reflection.V2.Data.Q_Implicit @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Q_Explicit @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Q_Equality @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Q_Meta @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Stubs.Reflection.V2.Data.aqualv))
    :qid fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.aqualv))
  :named fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.aqualv))
; inversion axiom
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.bv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12); use=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.bv_view)
     (is-FStar.Stubs.Reflection.V2.Data.Mkbv_view @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.bv_view))
    :qid fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.bv_view))
  :named fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.bv_view))
; inversion axiom
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(165,5-165,14); use=FStar.Stubs.Reflection.V2.Data.fsti(165,5-165,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Stubs.Reflection.V2.Data.comp_view)
     (or
      (is-FStar.Stubs.Reflection.V2.Data.C_Total @x1)
      (is-FStar.Stubs.Reflection.V2.Data.C_GTotal @x1)
      (is-FStar.Stubs.Reflection.V2.Data.C_Lemma @x1)
      (is-FStar.Stubs.Reflection.V2.Data.C_Eff @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Stubs.Reflection.V2.Data.comp_view))
    :qid fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.comp_view))
  :named fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.comp_view))
; inversion axiom
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(38,5-38,11); use=FStar.Tactics.NamedView.fsti(38,5-38,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.binder)
     (is-FStar.Tactics.NamedView.Mkbinder @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.binder))
    :qid fuel_guarded_inversion_FStar.Tactics.NamedView.binder))
  :named fuel_guarded_inversion_FStar.Tactics.NamedView.binder))
; inversion axiom
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(96,5-96,20); use=FStar.Tactics.NamedView.fsti(96,5-96,20)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Tactics.NamedView.named_term_view)
     (or
      (is-FStar.Tactics.NamedView.Tv_Var @x1)
      (is-FStar.Tactics.NamedView.Tv_BVar @x1)
      (is-FStar.Tactics.NamedView.Tv_FVar @x1)
      (is-FStar.Tactics.NamedView.Tv_UInst @x1)
      (is-FStar.Tactics.NamedView.Tv_App @x1)
      (is-FStar.Tactics.NamedView.Tv_Abs @x1)
      (is-FStar.Tactics.NamedView.Tv_Arrow @x1)
      (is-FStar.Tactics.NamedView.Tv_Type @x1)
      (is-FStar.Tactics.NamedView.Tv_Refine @x1)
      (is-FStar.Tactics.NamedView.Tv_Const @x1)
      (is-FStar.Tactics.NamedView.Tv_Uvar @x1)
      (is-FStar.Tactics.NamedView.Tv_Let @x1)
      (is-FStar.Tactics.NamedView.Tv_Match @x1)
      (is-FStar.Tactics.NamedView.Tv_AscribedT @x1)
      (is-FStar.Tactics.NamedView.Tv_AscribedC @x1)
      (is-FStar.Tactics.NamedView.Tv_Unknown @x1)
      (is-FStar.Tactics.NamedView.Tv_Unsupp @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Tactics.NamedView.named_term_view))
    :qid fuel_guarded_inversion_FStar.Tactics.NamedView.named_term_view))
  :named fuel_guarded_inversion_FStar.Tactics.NamedView.named_term_view))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.ctx_uvar_and_subst; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.ctx_uvar_and_subst (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.ctx_uvar_and_subst))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.argv; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.argv (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.V2.Data.argv))
; function token typing
;;; Fact-ids: Name FStar.Tactics.NamedView.branch; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.branch (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.branch))
; function token typing
;;; Fact-ids: Name FStar.Tactics.NamedView.bv; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.bv (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.bv))
; function token typing
;;; Fact-ids: Name FStar.Tactics.NamedView.comp; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.comp (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.comp))
; function token typing
;;; Fact-ids: Name FStar.Tactics.NamedView.match_returns_ascription; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.match_returns_ascription (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.match_returns_ascription))
; function token typing
;;; Fact-ids: Name FStar.Tactics.NamedView.simple_binder; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.simple_binder (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.simple_binder))
; haseq for Tm_refine_87a3dba5453ef74fda9f0336086dad8a
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Var__item__v; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_87a3dba5453ef74fda9f0336086dad8a))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_term_view)))
  :named haseqTm_refine_87a3dba5453ef74fda9f0336086dad8a))
; haseq for Tm_refine_b26ca2aff6a22929fb21b63f378a437f
;;; Fact-ids: Name FStar.Tactics.NamedView.simple_binder; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_b26ca2aff6a22929fb21b63f378a437f))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.binder)))
  :named haseqTm_refine_b26ca2aff6a22929fb21b63f378a437f))
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
     :pattern ((FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok))
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3))
     :pattern ((ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok.1))
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4))
     :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok.2))
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and (HasType @x3 (Tm_type @u0)) (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)))
      (HasType
       (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)
       (Tm_type (U_max (U_max @u0 @u2) @u1))))
     :pattern ((FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok.3)))
  :named kinding_FStar.Pervasives.Native.tuple3@tok))
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! (and
   ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (FStar.Pervasives.either@tok @u0 @u1))
     :pattern ((FStar.Pervasives.either@tok @u0 @u1))
     :qid kinding_FStar.Pervasives.either@tok))
   ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.either@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (FStar.Pervasives.either@tok @u0 @u1) @x2))
     :qid kinding_FStar.Pervasives.either@tok.1))
   ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType (FStar.Pervasives.either @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((FStar.Pervasives.either @u0 @u1 @x2 @x3))
     :qid kinding_FStar.Pervasives.either@tok.2)))
  :named kinding_FStar.Pervasives.either@tok))
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.aqualv (Tm_type U_zero))
  :named kinding_FStar.Stubs.Reflection.V2.Data.aqualv@tok))
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.bv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.bv_view (Tm_type U_zero))
  :named kinding_FStar.Stubs.Reflection.V2.Data.bv_view@tok))
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.comp_view (Tm_type U_zero))
  :named kinding_FStar.Stubs.Reflection.V2.Data.comp_view@tok))
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.binder (Tm_type U_zero))
  :named kinding_FStar.Tactics.NamedView.binder@tok))
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.named_term_view (Tm_type U_zero))
  :named kinding_FStar.Tactics.NamedView.named_term_view@tok))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; Projector equation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(44,2-44,7); use=FStar.Tactics.NamedView.fsti(44,2-44,7)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs @x0)
     (FStar.Tactics.NamedView.Mkbinder_@attrs @x0))
    :pattern ((FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs @x0))
    :qid proj_equation_FStar.Tactics.NamedView.Mkbinder_@attrs))
  :named proj_equation_FStar.Tactics.NamedView.Mkbinder_@attrs))
; Projector equation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Mkbinder__item__qual; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(43,2-43,6); use=FStar.Tactics.NamedView.fsti(43,2-43,6)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.__proj__Mkbinder__item__qual @x0)
     (FStar.Tactics.NamedView.Mkbinder_@qual @x0))
    :pattern ((FStar.Tactics.NamedView.__proj__Mkbinder__item__qual @x0))
    :qid proj_equation_FStar.Tactics.NamedView.Mkbinder_@qual))
  :named proj_equation_FStar.Tactics.NamedView.Mkbinder_@qual))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@0 (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@0))
  :named projection_inverse_FStar.Pervasives.Inl_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@1 (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @u1)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@1))
  :named projection_inverse_FStar.Pervasives.Inl_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@a (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@a))
  :named projection_inverse_FStar.Pervasives.Inl_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@b (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@b))
  :named projection_inverse_FStar.Pervasives.Inl_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@v (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@v))
  :named projection_inverse_FStar.Pervasives.Inl_@v))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@0 (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@0))
  :named projection_inverse_FStar.Pervasives.Inr_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@1 (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @u1)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@1))
  :named projection_inverse_FStar.Pervasives.Inr_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@a (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@a))
  :named projection_inverse_FStar.Pervasives.Inr_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@b (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@b))
  :named projection_inverse_FStar.Pervasives.Inr_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@v (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@v))
  :named projection_inverse_FStar.Pervasives.Inr_@v))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@0
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u0)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@0))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@1
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u1)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@2
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u2)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_1
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x6)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_2
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x7)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_3
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x8)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_a
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x3)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_a))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_b
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x4)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_b))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_c
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x5)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_c))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_c))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(169,4-169,9); use=FStar.Stubs.Reflection.V2.Data.fsti(169,4-169,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.C_Eff_@decrs
      (FStar.Stubs.Reflection.V2.Data.C_Eff @x0 @x1 @x2 @x3 @x4))
     @x4)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Eff @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Eff_@decrs))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Eff_@decrs))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(169,4-169,9); use=FStar.Stubs.Reflection.V2.Data.fsti(169,4-169,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.C_Eff_@eff_args
      (FStar.Stubs.Reflection.V2.Data.C_Eff @x0 @x1 @x2 @x3 @x4))
     @x3)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Eff @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Eff_@eff_args))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Eff_@eff_args))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(169,4-169,9); use=FStar.Stubs.Reflection.V2.Data.fsti(169,4-169,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.C_Eff_@eff_name
      (FStar.Stubs.Reflection.V2.Data.C_Eff @x0 @x1 @x2 @x3 @x4))
     @x1)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Eff @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Eff_@eff_name))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Eff_@eff_name))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(169,4-169,9); use=FStar.Stubs.Reflection.V2.Data.fsti(169,4-169,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.C_Eff_@result
      (FStar.Stubs.Reflection.V2.Data.C_Eff @x0 @x1 @x2 @x3 @x4))
     @x2)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Eff @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Eff_@result))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Eff_@result))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(169,4-169,9); use=FStar.Stubs.Reflection.V2.Data.fsti(169,4-169,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.C_Eff_@us
      (FStar.Stubs.Reflection.V2.Data.C_Eff @x0 @x1 @x2 @x3 @x4))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Eff @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Eff_@us))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Eff_@us))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(167,4-167,12); use=FStar.Stubs.Reflection.V2.Data.fsti(167,4-167,12)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.C_GTotal_@ret (FStar.Stubs.Reflection.V2.Data.C_GTotal @x0))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_GTotal @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_GTotal_@ret))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_GTotal_@ret))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(168,4-168,11); use=FStar.Stubs.Reflection.V2.Data.fsti(168,4-168,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.C_Lemma_@_0
      (FStar.Stubs.Reflection.V2.Data.C_Lemma @x0 @x1 @x2))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Lemma @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Lemma_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Lemma_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(168,4-168,11); use=FStar.Stubs.Reflection.V2.Data.fsti(168,4-168,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.C_Lemma_@_1
      (FStar.Stubs.Reflection.V2.Data.C_Lemma @x0 @x1 @x2))
     @x1)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Lemma @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Lemma_@_1))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Lemma_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(168,4-168,11); use=FStar.Stubs.Reflection.V2.Data.fsti(168,4-168,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.C_Lemma_@_2
      (FStar.Stubs.Reflection.V2.Data.C_Lemma @x0 @x1 @x2))
     @x2)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Lemma @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Lemma_@_2))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Lemma_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(166,4-166,11); use=FStar.Stubs.Reflection.V2.Data.fsti(166,4-166,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.C_Total_@ret (FStar.Stubs.Reflection.V2.Data.C_Total @x0))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Total @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Total_@ret))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Total_@ret))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.bv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12); use=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mkbv_view_@index
      (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x0 @x1 @x2))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mkbv_view @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbv_view_@index))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbv_view_@index))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.bv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12); use=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mkbv_view_@ppname
      (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x0 @x1 @x2))
     @x2)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mkbv_view @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbv_view_@ppname))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbv_view_@ppname))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.bv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12); use=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mkbv_view_@sort
      (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x0 @x1 @x2))
     @x1)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mkbv_view @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbv_view_@sort))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbv_view_@sort))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10); use=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10)
  (forall ((@x0 Term))
   (! (= (FStar.Stubs.Reflection.V2.Data.Q_Meta_@_0 (FStar.Stubs.Reflection.V2.Data.Q_Meta @x0)) @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Q_Meta @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Q_Meta_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Q_Meta_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(38,5-38,11); use=FStar.Tactics.NamedView.fsti(38,5-38,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.NamedView.Mkbinder_@attrs (FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
     @x4)
    :pattern ((FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.NamedView.Mkbinder_@attrs))
  :named projection_inverse_FStar.Tactics.NamedView.Mkbinder_@attrs))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(38,5-38,11); use=FStar.Tactics.NamedView.fsti(38,5-38,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.NamedView.Mkbinder_@ppname
      (FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
     @x1)
    :pattern ((FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.NamedView.Mkbinder_@ppname))
  :named projection_inverse_FStar.Tactics.NamedView.Mkbinder_@ppname))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(38,5-38,11); use=FStar.Tactics.NamedView.fsti(38,5-38,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.NamedView.Mkbinder_@qual (FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
     @x3)
    :pattern ((FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.NamedView.Mkbinder_@qual))
  :named projection_inverse_FStar.Tactics.NamedView.Mkbinder_@qual))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(38,5-38,11); use=FStar.Tactics.NamedView.fsti(38,5-38,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.NamedView.Mkbinder_@sort (FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
     @x2)
    :pattern ((FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.NamedView.Mkbinder_@sort))
  :named projection_inverse_FStar.Tactics.NamedView.Mkbinder_@sort))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(38,5-38,11); use=FStar.Tactics.NamedView.fsti(38,5-38,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.NamedView.Mkbinder_@uniq (FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
     @x0)
    :pattern ((FStar.Tactics.NamedView.Mkbinder @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.NamedView.Mkbinder_@uniq))
  :named projection_inverse_FStar.Tactics.NamedView.Mkbinder_@uniq))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(102,4-102,10); use=FStar.Tactics.NamedView.fsti(102,4-102,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Tactics.NamedView.Tv_Abs_@b (FStar.Tactics.NamedView.Tv_Abs @x0 @x1)) @x0)
    :pattern ((FStar.Tactics.NamedView.Tv_Abs @x0 @x1))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_Abs_@b))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_Abs_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(102,4-102,10); use=FStar.Tactics.NamedView.fsti(102,4-102,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Tactics.NamedView.Tv_Abs_@body (FStar.Tactics.NamedView.Tv_Abs @x0 @x1)) @x1)
    :pattern ((FStar.Tactics.NamedView.Tv_Abs @x0 @x1))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_Abs_@body))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_Abs_@body))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(101,4-101,10); use=FStar.Tactics.NamedView.fsti(101,4-101,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Tactics.NamedView.Tv_App_@a (FStar.Tactics.NamedView.Tv_App @x0 @x1)) @x1)
    :pattern ((FStar.Tactics.NamedView.Tv_App @x0 @x1))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_App_@a))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_App_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(101,4-101,10); use=FStar.Tactics.NamedView.fsti(101,4-101,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Tactics.NamedView.Tv_App_@hd (FStar.Tactics.NamedView.Tv_App @x0 @x1)) @x0)
    :pattern ((FStar.Tactics.NamedView.Tv_App @x0 @x1))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_App_@hd))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_App_@hd))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(103,4-103,12); use=FStar.Tactics.NamedView.fsti(103,4-103,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Tactics.NamedView.Tv_Arrow_@b (FStar.Tactics.NamedView.Tv_Arrow @x0 @x1)) @x0)
    :pattern ((FStar.Tactics.NamedView.Tv_Arrow @x0 @x1))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_Arrow_@b))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_Arrow_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(103,4-103,12); use=FStar.Tactics.NamedView.fsti(103,4-103,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Tactics.NamedView.Tv_Arrow_@c (FStar.Tactics.NamedView.Tv_Arrow @x0 @x1)) @x1)
    :pattern ((FStar.Tactics.NamedView.Tv_Arrow @x0 @x1))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_Arrow_@c))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_Arrow_@c))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(111,4-111,16); use=FStar.Tactics.NamedView.fsti(111,4-111,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Tactics.NamedView.Tv_AscribedC_@c (FStar.Tactics.NamedView.Tv_AscribedC @x0 @x1 @x2 @x3))
     @x1)
    :pattern ((FStar.Tactics.NamedView.Tv_AscribedC @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_AscribedC_@c))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_AscribedC_@c))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(111,4-111,16); use=FStar.Tactics.NamedView.fsti(111,4-111,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Tactics.NamedView.Tv_AscribedC_@e (FStar.Tactics.NamedView.Tv_AscribedC @x0 @x1 @x2 @x3))
     @x0)
    :pattern ((FStar.Tactics.NamedView.Tv_AscribedC @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_AscribedC_@e))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_AscribedC_@e))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(111,4-111,16); use=FStar.Tactics.NamedView.fsti(111,4-111,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Tactics.NamedView.Tv_AscribedC_@tac
      (FStar.Tactics.NamedView.Tv_AscribedC @x0 @x1 @x2 @x3))
     @x2)
    :pattern ((FStar.Tactics.NamedView.Tv_AscribedC @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_AscribedC_@tac))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_AscribedC_@tac))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(111,4-111,16); use=FStar.Tactics.NamedView.fsti(111,4-111,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Tactics.NamedView.Tv_AscribedC_@use_eq
      (FStar.Tactics.NamedView.Tv_AscribedC @x0 @x1 @x2 @x3))
     @x3)
    :pattern ((FStar.Tactics.NamedView.Tv_AscribedC @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_AscribedC_@use_eq))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_AscribedC_@use_eq))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(110,4-110,16); use=FStar.Tactics.NamedView.fsti(110,4-110,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Tactics.NamedView.Tv_AscribedT_@e (FStar.Tactics.NamedView.Tv_AscribedT @x0 @x1 @x2 @x3))
     @x0)
    :pattern ((FStar.Tactics.NamedView.Tv_AscribedT @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_AscribedT_@e))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_AscribedT_@e))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(110,4-110,16); use=FStar.Tactics.NamedView.fsti(110,4-110,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Tactics.NamedView.Tv_AscribedT_@t (FStar.Tactics.NamedView.Tv_AscribedT @x0 @x1 @x2 @x3))
     @x1)
    :pattern ((FStar.Tactics.NamedView.Tv_AscribedT @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_AscribedT_@t))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_AscribedT_@t))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(110,4-110,16); use=FStar.Tactics.NamedView.fsti(110,4-110,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Tactics.NamedView.Tv_AscribedT_@tac
      (FStar.Tactics.NamedView.Tv_AscribedT @x0 @x1 @x2 @x3))
     @x2)
    :pattern ((FStar.Tactics.NamedView.Tv_AscribedT @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_AscribedT_@tac))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_AscribedT_@tac))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(110,4-110,16); use=FStar.Tactics.NamedView.fsti(110,4-110,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Tactics.NamedView.Tv_AscribedT_@use_eq
      (FStar.Tactics.NamedView.Tv_AscribedT @x0 @x1 @x2 @x3))
     @x3)
    :pattern ((FStar.Tactics.NamedView.Tv_AscribedT @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_AscribedT_@use_eq))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_AscribedT_@use_eq))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(98,4-98,11); use=FStar.Tactics.NamedView.fsti(98,4-98,11)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Tv_BVar_@v (FStar.Tactics.NamedView.Tv_BVar @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Tv_BVar @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_BVar_@v))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_BVar_@v))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(106,4-106,12); use=FStar.Tactics.NamedView.fsti(106,4-106,12)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Tv_Const_@_0 (FStar.Tactics.NamedView.Tv_Const @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Tv_Const @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_Const_@_0))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_Const_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(99,4-99,11); use=FStar.Tactics.NamedView.fsti(99,4-99,11)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Tv_FVar_@v (FStar.Tactics.NamedView.Tv_FVar @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Tv_FVar @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_FVar_@v))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_FVar_@v))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,4-108,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.NamedView.Tv_Let_@attrs (FStar.Tactics.NamedView.Tv_Let @x0 @x1 @x2 @x3 @x4))
     @x1)
    :pattern ((FStar.Tactics.NamedView.Tv_Let @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_Let_@attrs))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_Let_@attrs))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,4-108,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.NamedView.Tv_Let_@b (FStar.Tactics.NamedView.Tv_Let @x0 @x1 @x2 @x3 @x4))
     @x2)
    :pattern ((FStar.Tactics.NamedView.Tv_Let @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_Let_@b))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_Let_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,4-108,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.NamedView.Tv_Let_@body (FStar.Tactics.NamedView.Tv_Let @x0 @x1 @x2 @x3 @x4))
     @x4)
    :pattern ((FStar.Tactics.NamedView.Tv_Let @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_Let_@body))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_Let_@body))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,4-108,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.NamedView.Tv_Let_@def (FStar.Tactics.NamedView.Tv_Let @x0 @x1 @x2 @x3 @x4))
     @x3)
    :pattern ((FStar.Tactics.NamedView.Tv_Let @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_Let_@def))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_Let_@def))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,4-108,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.NamedView.Tv_Let_@recf (FStar.Tactics.NamedView.Tv_Let @x0 @x1 @x2 @x3 @x4))
     @x0)
    :pattern ((FStar.Tactics.NamedView.Tv_Let @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_Let_@recf))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_Let_@recf))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(109,4-109,12); use=FStar.Tactics.NamedView.fsti(109,4-109,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.Tactics.NamedView.Tv_Match_@brs (FStar.Tactics.NamedView.Tv_Match @x0 @x1 @x2)) @x2)
    :pattern ((FStar.Tactics.NamedView.Tv_Match @x0 @x1 @x2))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_Match_@brs))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_Match_@brs))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(109,4-109,12); use=FStar.Tactics.NamedView.fsti(109,4-109,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.Tactics.NamedView.Tv_Match_@ret (FStar.Tactics.NamedView.Tv_Match @x0 @x1 @x2)) @x1)
    :pattern ((FStar.Tactics.NamedView.Tv_Match @x0 @x1 @x2))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_Match_@ret))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_Match_@ret))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(109,4-109,12); use=FStar.Tactics.NamedView.fsti(109,4-109,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.NamedView.Tv_Match_@scrutinee (FStar.Tactics.NamedView.Tv_Match @x0 @x1 @x2))
     @x0)
    :pattern ((FStar.Tactics.NamedView.Tv_Match @x0 @x1 @x2))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_Match_@scrutinee))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_Match_@scrutinee))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(105,4-105,13); use=FStar.Tactics.NamedView.fsti(105,4-105,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Tactics.NamedView.Tv_Refine_@b (FStar.Tactics.NamedView.Tv_Refine @x0 @x1)) @x0)
    :pattern ((FStar.Tactics.NamedView.Tv_Refine @x0 @x1))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_Refine_@b))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_Refine_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(105,4-105,13); use=FStar.Tactics.NamedView.fsti(105,4-105,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Tactics.NamedView.Tv_Refine_@ref (FStar.Tactics.NamedView.Tv_Refine @x0 @x1)) @x1)
    :pattern ((FStar.Tactics.NamedView.Tv_Refine @x0 @x1))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_Refine_@ref))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_Refine_@ref))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(104,4-104,11); use=FStar.Tactics.NamedView.fsti(104,4-104,11)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Tv_Type_@_0 (FStar.Tactics.NamedView.Tv_Type @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Tv_Type @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_Type_@_0))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_Type_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(100,4-100,12); use=FStar.Tactics.NamedView.fsti(100,4-100,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Tactics.NamedView.Tv_UInst_@us (FStar.Tactics.NamedView.Tv_UInst @x0 @x1)) @x1)
    :pattern ((FStar.Tactics.NamedView.Tv_UInst @x0 @x1))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_UInst_@us))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_UInst_@us))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(100,4-100,12); use=FStar.Tactics.NamedView.fsti(100,4-100,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Tactics.NamedView.Tv_UInst_@v (FStar.Tactics.NamedView.Tv_UInst @x0 @x1)) @x0)
    :pattern ((FStar.Tactics.NamedView.Tv_UInst @x0 @x1))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_UInst_@v))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_UInst_@v))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(107,4-107,11); use=FStar.Tactics.NamedView.fsti(107,4-107,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Tactics.NamedView.Tv_Uvar_@_0 (FStar.Tactics.NamedView.Tv_Uvar @x0 @x1)) @x0)
    :pattern ((FStar.Tactics.NamedView.Tv_Uvar @x0 @x1))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_Uvar_@_0))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_Uvar_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(107,4-107,11); use=FStar.Tactics.NamedView.fsti(107,4-107,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Tactics.NamedView.Tv_Uvar_@_1 (FStar.Tactics.NamedView.Tv_Uvar @x0 @x1)) @x1)
    :pattern ((FStar.Tactics.NamedView.Tv_Uvar @x0 @x1))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_Uvar_@_1))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_Uvar_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(97,4-97,10); use=FStar.Tactics.NamedView.fsti(97,4-97,10)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Tv_Var_@v (FStar.Tactics.NamedView.Tv_Var @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Tv_Var @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Tv_Var_@v))
  :named projection_inverse_FStar.Tactics.NamedView.Tv_Var_@v))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Var__item__v; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(97,4-97,10); use=FStar.Tactics.NamedView.fsti(97,4-97,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_87a3dba5453ef74fda9f0336086dad8a)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_term_view)
      ;; def=FStar.Tactics.NamedView.fsti(97,4-97,10); use=FStar.Tactics.NamedView.fsti(97,4-97,10)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Var @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_87a3dba5453ef74fda9f0336086dad8a))
    :qid refinement_interpretation_Tm_refine_87a3dba5453ef74fda9f0336086dad8a))
  :named refinement_interpretation_Tm_refine_87a3dba5453ef74fda9f0336086dad8a))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.simple_binder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(49,21-49,49); use=FStar.Tactics.NamedView.fsti(49,21-49,49)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b26ca2aff6a22929fb21b63f378a437f)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.binder)
      ;; def=FStar.Tactics.NamedView.fsti(49,30-49,48); use=FStar.Tactics.NamedView.fsti(49,30-49,48)
      (Valid
       ;; def=FStar.Tactics.NamedView.fsti(49,30-49,48); use=FStar.Tactics.NamedView.fsti(49,30-49,48)
       (FStar.Tactics.NamedView.is_simple_binder @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_b26ca2aff6a22929fb21b63f378a437f))
    :qid refinement_interpretation_Tm_refine_b26ca2aff6a22929fb21b63f378a437f))
  :named refinement_interpretation_Tm_refine_b26ca2aff6a22929fb21b63f378a437f))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Var__item__v; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_87a3dba5453ef74fda9f0336086dad8a (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_87a3dba5453ef74fda9f0336086dad8a))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.simple_binder; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_b26ca2aff6a22929fb21b63f378a437f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b26ca2aff6a22929fb21b63f378a437f))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x5
       (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid subterm_ordering_FStar.Pervasives.Inl))
  :named subterm_ordering_FStar.Pervasives.Inl))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x5
       (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid subterm_ordering_FStar.Pervasives.Inr))
  :named subterm_ordering_FStar.Pervasives.Inr))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Fuel)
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
     (@x11 Term)
     (@x12 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12)))
    :qid subterm_ordering_FStar.Pervasives.Native.Mktuple3))
  :named subterm_ordering_FStar.Pervasives.Native.Mktuple3))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(169,4-169,9); use=FStar.Stubs.Reflection.V2.Data.fsti(169,4-169,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Eff @x1 @x2 @x3 @x4 @x5)
      FStar.Stubs.Reflection.V2.Data.comp_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Reflection.V2.Data.C_Eff @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Reflection.V2.Data.C_Eff @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Stubs.Reflection.V2.Data.C_Eff @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Stubs.Reflection.V2.Data.C_Eff @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Stubs.Reflection.V2.Data.C_Eff @x1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Eff @x1 @x2 @x3 @x4 @x5)
       FStar.Stubs.Reflection.V2.Data.comp_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Eff))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Eff))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(167,4-167,12); use=FStar.Stubs.Reflection.V2.Data.fsti(167,4-167,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_GTotal @x1)
      FStar.Stubs.Reflection.V2.Data.comp_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.C_GTotal @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_GTotal @x1)
       FStar.Stubs.Reflection.V2.Data.comp_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_GTotal))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_GTotal))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(168,4-168,11); use=FStar.Stubs.Reflection.V2.Data.fsti(168,4-168,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Lemma @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.comp_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Reflection.V2.Data.C_Lemma @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Reflection.V2.Data.C_Lemma @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Stubs.Reflection.V2.Data.C_Lemma @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Lemma @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.comp_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Lemma))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Lemma))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.comp_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Total; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_GTotal; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Lemma; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Eff; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(166,4-166,11); use=FStar.Stubs.Reflection.V2.Data.fsti(166,4-166,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Total @x1)
      FStar.Stubs.Reflection.V2.Data.comp_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.C_Total @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Total @x1)
       FStar.Stubs.Reflection.V2.Data.comp_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Total))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Total))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.bv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12); use=FStar.Stubs.Reflection.V2.Data.fsti(95,5-95,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.bv_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Mkbv_view @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.bv_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Mkbv_view))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Mkbv_view))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10); use=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Q_Meta @x1)
      FStar.Stubs.Reflection.V2.Data.aqualv)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.Q_Meta @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Q_Meta @x1)
       FStar.Stubs.Reflection.V2.Data.aqualv))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Q_Meta))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Q_Meta))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.binder; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkbinder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(38,5-38,11); use=FStar.Tactics.NamedView.fsti(38,5-38,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)
      FStar.Tactics.NamedView.binder)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Mkbinder @x1 @x2 @x3 @x4 @x5)
       FStar.Tactics.NamedView.binder))
    :qid subterm_ordering_FStar.Tactics.NamedView.Mkbinder))
  :named subterm_ordering_FStar.Tactics.NamedView.Mkbinder))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(102,4-102,10); use=FStar.Tactics.NamedView.fsti(102,4-102,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_Abs @x1 @x2)
      FStar.Tactics.NamedView.named_term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.NamedView.Tv_Abs @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.NamedView.Tv_Abs @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_Abs @x1 @x2)
       FStar.Tactics.NamedView.named_term_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Tv_Abs))
  :named subterm_ordering_FStar.Tactics.NamedView.Tv_Abs))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(101,4-101,10); use=FStar.Tactics.NamedView.fsti(101,4-101,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_App @x1 @x2)
      FStar.Tactics.NamedView.named_term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.NamedView.Tv_App @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.NamedView.Tv_App @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_App @x1 @x2)
       FStar.Tactics.NamedView.named_term_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Tv_App))
  :named subterm_ordering_FStar.Tactics.NamedView.Tv_App))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(103,4-103,12); use=FStar.Tactics.NamedView.fsti(103,4-103,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_Arrow @x1 @x2)
      FStar.Tactics.NamedView.named_term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.NamedView.Tv_Arrow @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.NamedView.Tv_Arrow @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_Arrow @x1 @x2)
       FStar.Tactics.NamedView.named_term_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Tv_Arrow))
  :named subterm_ordering_FStar.Tactics.NamedView.Tv_Arrow))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(111,4-111,16); use=FStar.Tactics.NamedView.fsti(111,4-111,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_AscribedC @x1 @x2 @x3 @x4)
      FStar.Tactics.NamedView.named_term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.NamedView.Tv_AscribedC @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.NamedView.Tv_AscribedC @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Tactics.NamedView.Tv_AscribedC @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Tactics.NamedView.Tv_AscribedC @x1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_AscribedC @x1 @x2 @x3 @x4)
       FStar.Tactics.NamedView.named_term_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Tv_AscribedC))
  :named subterm_ordering_FStar.Tactics.NamedView.Tv_AscribedC))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(110,4-110,16); use=FStar.Tactics.NamedView.fsti(110,4-110,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_AscribedT @x1 @x2 @x3 @x4)
      FStar.Tactics.NamedView.named_term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.NamedView.Tv_AscribedT @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.NamedView.Tv_AscribedT @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Tactics.NamedView.Tv_AscribedT @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Tactics.NamedView.Tv_AscribedT @x1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_AscribedT @x1 @x2 @x3 @x4)
       FStar.Tactics.NamedView.named_term_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Tv_AscribedT))
  :named subterm_ordering_FStar.Tactics.NamedView.Tv_AscribedT))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(98,4-98,11); use=FStar.Tactics.NamedView.fsti(98,4-98,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_BVar @x1)
      FStar.Tactics.NamedView.named_term_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.NamedView.Tv_BVar @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_BVar @x1)
       FStar.Tactics.NamedView.named_term_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Tv_BVar))
  :named subterm_ordering_FStar.Tactics.NamedView.Tv_BVar))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(106,4-106,12); use=FStar.Tactics.NamedView.fsti(106,4-106,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_Const @x1)
      FStar.Tactics.NamedView.named_term_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.NamedView.Tv_Const @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_Const @x1)
       FStar.Tactics.NamedView.named_term_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Tv_Const))
  :named subterm_ordering_FStar.Tactics.NamedView.Tv_Const))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(99,4-99,11); use=FStar.Tactics.NamedView.fsti(99,4-99,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_FVar @x1)
      FStar.Tactics.NamedView.named_term_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.NamedView.Tv_FVar @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_FVar @x1)
       FStar.Tactics.NamedView.named_term_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Tv_FVar))
  :named subterm_ordering_FStar.Tactics.NamedView.Tv_FVar))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,4-108,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_Let @x1 @x2 @x3 @x4 @x5)
      FStar.Tactics.NamedView.named_term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.NamedView.Tv_Let @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.NamedView.Tv_Let @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Tactics.NamedView.Tv_Let @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Tactics.NamedView.Tv_Let @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Tactics.NamedView.Tv_Let @x1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_Let @x1 @x2 @x3 @x4 @x5)
       FStar.Tactics.NamedView.named_term_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Tv_Let))
  :named subterm_ordering_FStar.Tactics.NamedView.Tv_Let))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(109,4-109,12); use=FStar.Tactics.NamedView.fsti(109,4-109,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_Match @x1 @x2 @x3)
      FStar.Tactics.NamedView.named_term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.NamedView.Tv_Match @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.NamedView.Tv_Match @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Tactics.NamedView.Tv_Match @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_Match @x1 @x2 @x3)
       FStar.Tactics.NamedView.named_term_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Tv_Match))
  :named subterm_ordering_FStar.Tactics.NamedView.Tv_Match))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(105,4-105,13); use=FStar.Tactics.NamedView.fsti(105,4-105,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_Refine @x1 @x2)
      FStar.Tactics.NamedView.named_term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.NamedView.Tv_Refine @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.NamedView.Tv_Refine @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_Refine @x1 @x2)
       FStar.Tactics.NamedView.named_term_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Tv_Refine))
  :named subterm_ordering_FStar.Tactics.NamedView.Tv_Refine))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(104,4-104,11); use=FStar.Tactics.NamedView.fsti(104,4-104,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_Type @x1)
      FStar.Tactics.NamedView.named_term_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.NamedView.Tv_Type @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_Type @x1)
       FStar.Tactics.NamedView.named_term_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Tv_Type))
  :named subterm_ordering_FStar.Tactics.NamedView.Tv_Type))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(100,4-100,12); use=FStar.Tactics.NamedView.fsti(100,4-100,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_UInst @x1 @x2)
      FStar.Tactics.NamedView.named_term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.NamedView.Tv_UInst @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.NamedView.Tv_UInst @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_UInst @x1 @x2)
       FStar.Tactics.NamedView.named_term_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Tv_UInst))
  :named subterm_ordering_FStar.Tactics.NamedView.Tv_UInst))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(107,4-107,11); use=FStar.Tactics.NamedView.fsti(107,4-107,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_Uvar @x1 @x2)
      FStar.Tactics.NamedView.named_term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.NamedView.Tv_Uvar @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.NamedView.Tv_Uvar @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_Uvar @x1 @x2)
       FStar.Tactics.NamedView.named_term_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Tv_Uvar))
  :named subterm_ordering_FStar.Tactics.NamedView.Tv_Uvar))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(97,4-97,10); use=FStar.Tactics.NamedView.fsti(97,4-97,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Tv_Var @x1)
      FStar.Tactics.NamedView.named_term_view)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.Tactics.NamedView.Tv_Var @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Tv_Var @x1)
       FStar.Tactics.NamedView.named_term_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Tv_Var))
  :named subterm_ordering_FStar.Tactics.NamedView.Tv_Var))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4) @x5)
     (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4) @x5))
    :pattern ((FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :qid token_correspondence_FStar.Pervasives.Native.tuple3@tok))
  :named token_correspondence_FStar.Pervasives.Native.tuple3@tok))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Pervasives.either@tok @u0 @u1) @x2) @x3)
     (FStar.Pervasives.either @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.either@tok @u0 @u1) @x2) @x3))
    :pattern ((FStar.Pervasives.either @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.Pervasives.either@tok))
  :named token_correspondence_FStar.Pervasives.either@tok))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.ctx_uvar_and_subst; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.ctx_uvar_and_subst (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.ctx_uvar_and_subst))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.argv; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.argv (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.V2.Data.argv))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(79,4-79,14); use=FStar.Stubs.Reflection.V2.Data.fsti(79,4-79,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.aqualv)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(44,2-44,7); use=FStar.Tactics.NamedView.fsti(44,2-44,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.binder)
     (HasType
      (FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs @x0)
      (Prims.list U_zero FStar.Tactics.NamedView.term)))
    :pattern ((FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs @x0))
    :qid typing_FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs))
  :named typing_FStar.Tactics.NamedView.__proj__Mkbinder__item__attrs))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Mkbinder__item__qual; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(43,2-43,6); use=FStar.Tactics.NamedView.fsti(43,2-43,6)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.binder)
     (HasType
      (FStar.Tactics.NamedView.__proj__Mkbinder__item__qual @x0)
      FStar.Stubs.Reflection.V2.Data.aqualv))
    :pattern ((FStar.Tactics.NamedView.__proj__Mkbinder__item__qual @x0))
    :qid typing_FStar.Tactics.NamedView.__proj__Mkbinder__item__qual))
  :named typing_FStar.Tactics.NamedView.__proj__Mkbinder__item__qual))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.branch; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.branch (Tm_type U_zero))
  :named typing_FStar.Tactics.NamedView.branch))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.bv; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.bv (Tm_type U_zero)) :named typing_FStar.Tactics.NamedView.bv))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.comp; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.comp (Tm_type U_zero))
  :named typing_FStar.Tactics.NamedView.comp))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.is_simple_binder; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(48,4-48,20); use=FStar.Tactics.NamedView.fsti(48,4-48,20)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.binder)
     (HasType (FStar.Tactics.NamedView.is_simple_binder @x0) Prims.prop))
    :pattern ((FStar.Tactics.NamedView.is_simple_binder @x0))
    :qid typing_FStar.Tactics.NamedView.is_simple_binder))
  :named typing_FStar.Tactics.NamedView.is_simple_binder))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.match_returns_ascription; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.match_returns_ascription (Tm_type U_zero))
  :named typing_FStar.Tactics.NamedView.match_returns_ascription))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.simple_binder; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.simple_binder (Tm_type U_zero))
  :named typing_FStar.Tactics.NamedView.simple_binder))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_Var; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(97,4-97,10); use=FStar.Tactics.NamedView.fsti(97,4-97,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_term_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Tv_Var @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_Var @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Tv_Var))
  :named typing_FStar.Tactics.NamedView.uu___is_Tv_Var))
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
;;; Fact-ids: Name Prims.uu___is_Nil; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (Prims.uu___is_Nil @u0 @x1 @x2) Prims.bool))
    :pattern ((Prims.uu___is_Nil @u0 @x1 @x2))
    :qid typing_Prims.uu___is_Nil))
  :named typing_Prims.uu___is_Nil))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.Q_Equality@tok FStar.Stubs.Reflection.V2.Data.aqualv)
  :named typing_tok_FStar.Stubs.Reflection.V2.Data.Q_Equality@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok FStar.Stubs.Reflection.V2.Data.aqualv)
  :named typing_tok_FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok FStar.Stubs.Reflection.V2.Data.aqualv)
  :named typing_tok_FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.Tv_Unknown@tok FStar.Tactics.NamedView.named_term_view)
  :named typing_tok_FStar.Tactics.NamedView.Tv_Unknown@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Tactics.NamedView.named_term_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Var; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_BVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_FVar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_UInst; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_App; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Abs; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Arrow; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Type; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Refine; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Const; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Uvar; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Match; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedT; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_AscribedC; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unknown; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Tv_Unsupp; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.Tv_Unsupp@tok FStar.Tactics.NamedView.named_term_view)
  :named typing_tok_FStar.Tactics.NamedView.Tv_Unsupp@tok))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_Var? _}).
;   (* - Could not prove post-condition *) ~(Tv_Var? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_Var__item__v’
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
       (HasType @x0 Tm_refine_87a3dba5453ef74fda9f0336086dad8a)
       ;; def=FStar.Tactics.NamedView.fsti(97,4-97,10); use=FStar.Tactics.NamedView.fsti(97,16-97,17)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(97,4-97,10); use=FStar.Tactics.NamedView.fsti(97,16-97,17)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Var @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_Var__item__v, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Tv_BVar (Term) Term)
(declare-fun Tm_refine_2041770b714b0ea10869e92b575e16fd () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_BVar; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(98,4-98,11); use=FStar.Tactics.NamedView.fsti(98,4-98,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Tv_BVar @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Tv_BVar @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_BVar @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Tv_BVar))
  :named disc_equation_FStar.Tactics.NamedView.Tv_BVar))
; haseq for Tm_refine_2041770b714b0ea10869e92b575e16fd
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_BVar__item__v; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_2041770b714b0ea10869e92b575e16fd))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_term_view)))
  :named haseqTm_refine_2041770b714b0ea10869e92b575e16fd))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_BVar__item__v; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(98,4-98,11); use=FStar.Tactics.NamedView.fsti(98,4-98,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_2041770b714b0ea10869e92b575e16fd)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_term_view)
      ;; def=FStar.Tactics.NamedView.fsti(98,4-98,11); use=FStar.Tactics.NamedView.fsti(98,4-98,11)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_BVar @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_2041770b714b0ea10869e92b575e16fd))
    :qid refinement_interpretation_Tm_refine_2041770b714b0ea10869e92b575e16fd))
  :named refinement_interpretation_Tm_refine_2041770b714b0ea10869e92b575e16fd))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_BVar__item__v; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_2041770b714b0ea10869e92b575e16fd (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_2041770b714b0ea10869e92b575e16fd))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_BVar; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(98,4-98,11); use=FStar.Tactics.NamedView.fsti(98,4-98,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_term_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Tv_BVar @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_BVar @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Tv_BVar))
  :named typing_FStar.Tactics.NamedView.uu___is_Tv_BVar))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_BVar? _}).
;   (* - Could not prove post-condition *) ~(Tv_BVar? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_BVar__item__v’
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
       (HasType @x0 Tm_refine_2041770b714b0ea10869e92b575e16fd)
       ;; def=FStar.Tactics.NamedView.fsti(98,4-98,11); use=FStar.Tactics.NamedView.fsti(98,16-98,17)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(98,4-98,11); use=FStar.Tactics.NamedView.fsti(98,16-98,17)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_BVar @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_BVar__item__v, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Tv_FVar (Term) Term)
(declare-fun Tm_refine_7aae385a6086c7833dd8519240cd12b3 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_FVar; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(99,4-99,11); use=FStar.Tactics.NamedView.fsti(99,4-99,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Tv_FVar @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Tv_FVar @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_FVar @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Tv_FVar))
  :named disc_equation_FStar.Tactics.NamedView.Tv_FVar))
; haseq for Tm_refine_7aae385a6086c7833dd8519240cd12b3
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_FVar__item__v; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_7aae385a6086c7833dd8519240cd12b3))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_term_view)))
  :named haseqTm_refine_7aae385a6086c7833dd8519240cd12b3))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_FVar__item__v; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(99,4-99,11); use=FStar.Tactics.NamedView.fsti(99,4-99,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_7aae385a6086c7833dd8519240cd12b3)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_term_view)
      ;; def=FStar.Tactics.NamedView.fsti(99,4-99,11); use=FStar.Tactics.NamedView.fsti(99,4-99,11)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_FVar @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_7aae385a6086c7833dd8519240cd12b3))
    :qid refinement_interpretation_Tm_refine_7aae385a6086c7833dd8519240cd12b3))
  :named refinement_interpretation_Tm_refine_7aae385a6086c7833dd8519240cd12b3))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_FVar__item__v; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_7aae385a6086c7833dd8519240cd12b3 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_7aae385a6086c7833dd8519240cd12b3))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_FVar; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(99,4-99,11); use=FStar.Tactics.NamedView.fsti(99,4-99,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_term_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Tv_FVar @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_FVar @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Tv_FVar))
  :named typing_FStar.Tactics.NamedView.uu___is_Tv_FVar))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_FVar? _}).
;   (* - Could not prove post-condition *) ~(Tv_FVar? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_FVar__item__v’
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
       (HasType @x0 Tm_refine_7aae385a6086c7833dd8519240cd12b3)
       ;; def=FStar.Tactics.NamedView.fsti(99,4-99,11); use=FStar.Tactics.NamedView.fsti(99,16-99,17)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(99,4-99,11); use=FStar.Tactics.NamedView.fsti(99,16-99,17)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_FVar @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_FVar__item__v, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Tv_UInst (Term) Term)
(declare-fun Tm_refine_655439b8882f5161418b9e9a204ac9a0 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_UInst; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(100,4-100,12); use=FStar.Tactics.NamedView.fsti(100,4-100,12)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Tv_UInst @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Tv_UInst @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_UInst @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Tv_UInst))
  :named disc_equation_FStar.Tactics.NamedView.Tv_UInst))
; haseq for Tm_refine_655439b8882f5161418b9e9a204ac9a0
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_UInst__item__v; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_655439b8882f5161418b9e9a204ac9a0))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_term_view)))
  :named haseqTm_refine_655439b8882f5161418b9e9a204ac9a0))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_UInst__item__v; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(100,4-100,12); use=FStar.Tactics.NamedView.fsti(100,4-100,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_655439b8882f5161418b9e9a204ac9a0)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_term_view)
      ;; def=FStar.Tactics.NamedView.fsti(100,4-100,12); use=FStar.Tactics.NamedView.fsti(100,4-100,12)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_UInst @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_655439b8882f5161418b9e9a204ac9a0))
    :qid refinement_interpretation_Tm_refine_655439b8882f5161418b9e9a204ac9a0))
  :named refinement_interpretation_Tm_refine_655439b8882f5161418b9e9a204ac9a0))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_UInst__item__v; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_655439b8882f5161418b9e9a204ac9a0 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_655439b8882f5161418b9e9a204ac9a0))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_UInst; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(100,4-100,12); use=FStar.Tactics.NamedView.fsti(100,4-100,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_term_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Tv_UInst @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_UInst @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Tv_UInst))
  :named typing_FStar.Tactics.NamedView.uu___is_Tv_UInst))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_UInst? _}).
;   (* - Could not prove post-condition *) ~(Tv_UInst? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_UInst__item__v’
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
       (HasType @x0 Tm_refine_655439b8882f5161418b9e9a204ac9a0)
       ;; def=FStar.Tactics.NamedView.fsti(100,4-100,12); use=FStar.Tactics.NamedView.fsti(100,16-100,17)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(100,4-100,12); use=FStar.Tactics.NamedView.fsti(100,16-100,17)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_UInst @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_UInst__item__v, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_UInst? _}).
;   (* - Could not prove post-condition *) ~(Tv_UInst? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_UInst__item__us’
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
       (HasType @x0 Tm_refine_655439b8882f5161418b9e9a204ac9a0)
       ;; def=FStar.Tactics.NamedView.fsti(100,4-100,12); use=FStar.Tactics.NamedView.fsti(100,24-100,26)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(100,4-100,12); use=FStar.Tactics.NamedView.fsti(100,24-100,26)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_UInst @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_UInst__item__us, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Tv_App (Term) Term)
(declare-fun Tm_refine_cffc8fe5fb5b8b45155c826839a0836a () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_App; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(101,4-101,10); use=FStar.Tactics.NamedView.fsti(101,4-101,10)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Tv_App @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Tv_App @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_App @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Tv_App))
  :named disc_equation_FStar.Tactics.NamedView.Tv_App))
; haseq for Tm_refine_cffc8fe5fb5b8b45155c826839a0836a
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_App__item__hd; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_cffc8fe5fb5b8b45155c826839a0836a))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_term_view)))
  :named haseqTm_refine_cffc8fe5fb5b8b45155c826839a0836a))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_App__item__hd; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(101,4-101,10); use=FStar.Tactics.NamedView.fsti(101,4-101,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_cffc8fe5fb5b8b45155c826839a0836a)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_term_view)
      ;; def=FStar.Tactics.NamedView.fsti(101,4-101,10); use=FStar.Tactics.NamedView.fsti(101,4-101,10)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_App @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_cffc8fe5fb5b8b45155c826839a0836a))
    :qid refinement_interpretation_Tm_refine_cffc8fe5fb5b8b45155c826839a0836a))
  :named refinement_interpretation_Tm_refine_cffc8fe5fb5b8b45155c826839a0836a))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_App__item__hd; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_cffc8fe5fb5b8b45155c826839a0836a (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_cffc8fe5fb5b8b45155c826839a0836a))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_App; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(101,4-101,10); use=FStar.Tactics.NamedView.fsti(101,4-101,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_term_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Tv_App @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_App @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Tv_App))
  :named typing_FStar.Tactics.NamedView.uu___is_Tv_App))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_App? _}).
;   (* - Could not prove post-condition *) ~(Tv_App? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_App__item__hd’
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
       (HasType @x0 Tm_refine_cffc8fe5fb5b8b45155c826839a0836a)
       ;; def=FStar.Tactics.NamedView.fsti(101,4-101,10); use=FStar.Tactics.NamedView.fsti(101,16-101,18)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(101,4-101,10); use=FStar.Tactics.NamedView.fsti(101,16-101,18)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_App @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_App__item__hd, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_App? _}).
;   (* - Could not prove post-condition *) ~(Tv_App? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_App__item__a’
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
       (HasType @x0 Tm_refine_cffc8fe5fb5b8b45155c826839a0836a)
       ;; def=FStar.Tactics.NamedView.fsti(101,4-101,10); use=FStar.Tactics.NamedView.fsti(101,27-101,28)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(101,4-101,10); use=FStar.Tactics.NamedView.fsti(101,27-101,28)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_App @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_App__item__a, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Tv_Abs (Term) Term)
(declare-fun Tm_refine_5d3cef9f2193748f571d405779044e57 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_Abs; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(102,4-102,10); use=FStar.Tactics.NamedView.fsti(102,4-102,10)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Tv_Abs @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Tv_Abs @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_Abs @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Tv_Abs))
  :named disc_equation_FStar.Tactics.NamedView.Tv_Abs))
; haseq for Tm_refine_5d3cef9f2193748f571d405779044e57
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Abs__item__b; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_5d3cef9f2193748f571d405779044e57))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_term_view)))
  :named haseqTm_refine_5d3cef9f2193748f571d405779044e57))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Abs__item__b; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(102,4-102,10); use=FStar.Tactics.NamedView.fsti(102,4-102,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_5d3cef9f2193748f571d405779044e57)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_term_view)
      ;; def=FStar.Tactics.NamedView.fsti(102,4-102,10); use=FStar.Tactics.NamedView.fsti(102,4-102,10)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Abs @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_5d3cef9f2193748f571d405779044e57))
    :qid refinement_interpretation_Tm_refine_5d3cef9f2193748f571d405779044e57))
  :named refinement_interpretation_Tm_refine_5d3cef9f2193748f571d405779044e57))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Abs__item__b; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_5d3cef9f2193748f571d405779044e57 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_5d3cef9f2193748f571d405779044e57))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_Abs; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(102,4-102,10); use=FStar.Tactics.NamedView.fsti(102,4-102,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_term_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Tv_Abs @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_Abs @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Tv_Abs))
  :named typing_FStar.Tactics.NamedView.uu___is_Tv_Abs))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_Abs? _}).
;   (* - Could not prove post-condition *) ~(Tv_Abs? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_Abs__item__b’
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
       (HasType @x0 Tm_refine_5d3cef9f2193748f571d405779044e57)
       ;; def=FStar.Tactics.NamedView.fsti(102,4-102,10); use=FStar.Tactics.NamedView.fsti(102,16-102,17)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(102,4-102,10); use=FStar.Tactics.NamedView.fsti(102,16-102,17)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Abs @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_Abs__item__b, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_Abs? _}).
;   (* - Could not prove post-condition *) ~(Tv_Abs? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_Abs__item__body’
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
       (HasType @x0 Tm_refine_5d3cef9f2193748f571d405779044e57)
       ;; def=FStar.Tactics.NamedView.fsti(102,4-102,10); use=FStar.Tactics.NamedView.fsti(102,28-102,32)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(102,4-102,10); use=FStar.Tactics.NamedView.fsti(102,28-102,32)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Abs @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_Abs__item__body, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Tv_Arrow (Term) Term)
(declare-fun Tm_refine_f2276b7d8e23c26ee3ba9a535c3c060a () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_Arrow; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(103,4-103,12); use=FStar.Tactics.NamedView.fsti(103,4-103,12)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Tv_Arrow @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Tv_Arrow @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_Arrow @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Tv_Arrow))
  :named disc_equation_FStar.Tactics.NamedView.Tv_Arrow))
; haseq for Tm_refine_f2276b7d8e23c26ee3ba9a535c3c060a
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Arrow__item__b; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f2276b7d8e23c26ee3ba9a535c3c060a))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_term_view)))
  :named haseqTm_refine_f2276b7d8e23c26ee3ba9a535c3c060a))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Arrow__item__b; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(103,4-103,12); use=FStar.Tactics.NamedView.fsti(103,4-103,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_f2276b7d8e23c26ee3ba9a535c3c060a)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_term_view)
      ;; def=FStar.Tactics.NamedView.fsti(103,4-103,12); use=FStar.Tactics.NamedView.fsti(103,4-103,12)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Arrow @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f2276b7d8e23c26ee3ba9a535c3c060a))
    :qid refinement_interpretation_Tm_refine_f2276b7d8e23c26ee3ba9a535c3c060a))
  :named refinement_interpretation_Tm_refine_f2276b7d8e23c26ee3ba9a535c3c060a))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Arrow__item__b; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_f2276b7d8e23c26ee3ba9a535c3c060a (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f2276b7d8e23c26ee3ba9a535c3c060a))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_Arrow; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(103,4-103,12); use=FStar.Tactics.NamedView.fsti(103,4-103,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_term_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Tv_Arrow @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_Arrow @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Tv_Arrow))
  :named typing_FStar.Tactics.NamedView.uu___is_Tv_Arrow))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_Arrow? _}).
;   (* - Could not prove post-condition *) ~(Tv_Arrow? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_Arrow__item__b’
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
       (HasType @x0 Tm_refine_f2276b7d8e23c26ee3ba9a535c3c060a)
       ;; def=FStar.Tactics.NamedView.fsti(103,4-103,12); use=FStar.Tactics.NamedView.fsti(103,16-103,17)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(103,4-103,12); use=FStar.Tactics.NamedView.fsti(103,16-103,17)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Arrow @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_Arrow__item__b, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_Arrow? _}).
;   (* - Could not prove post-condition *) ~(Tv_Arrow? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_Arrow__item__c’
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
       (HasType @x0 Tm_refine_f2276b7d8e23c26ee3ba9a535c3c060a)
       ;; def=FStar.Tactics.NamedView.fsti(103,4-103,12); use=FStar.Tactics.NamedView.fsti(103,28-103,29)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(103,4-103,12); use=FStar.Tactics.NamedView.fsti(103,28-103,29)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Arrow @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_Arrow__item__c, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Tv_Type (Term) Term)
(declare-fun Tm_refine_b305bae344c1a3fca91e8645cdcd9dd7 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_Type; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(104,4-104,11); use=FStar.Tactics.NamedView.fsti(104,4-104,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Tv_Type @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Tv_Type @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_Type @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Tv_Type))
  :named disc_equation_FStar.Tactics.NamedView.Tv_Type))
; haseq for Tm_refine_b305bae344c1a3fca91e8645cdcd9dd7
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Type__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_b305bae344c1a3fca91e8645cdcd9dd7))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_term_view)))
  :named haseqTm_refine_b305bae344c1a3fca91e8645cdcd9dd7))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Type__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(104,4-104,11); use=FStar.Tactics.NamedView.fsti(104,4-104,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b305bae344c1a3fca91e8645cdcd9dd7)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_term_view)
      ;; def=FStar.Tactics.NamedView.fsti(104,4-104,11); use=FStar.Tactics.NamedView.fsti(104,4-104,11)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Type @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_b305bae344c1a3fca91e8645cdcd9dd7))
    :qid refinement_interpretation_Tm_refine_b305bae344c1a3fca91e8645cdcd9dd7))
  :named refinement_interpretation_Tm_refine_b305bae344c1a3fca91e8645cdcd9dd7))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Type__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_b305bae344c1a3fca91e8645cdcd9dd7 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b305bae344c1a3fca91e8645cdcd9dd7))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_Type; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(104,4-104,11); use=FStar.Tactics.NamedView.fsti(104,4-104,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_term_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Tv_Type @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_Type @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Tv_Type))
  :named typing_FStar.Tactics.NamedView.uu___is_Tv_Type))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_Type? _}).
;   (* - Could not prove post-condition *) ~(Tv_Type? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_Type__item___0’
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
       (HasType @x0 Tm_refine_b305bae344c1a3fca91e8645cdcd9dd7)
       ;; def=FStar.Tactics.NamedView.fsti(104,4-104,11); use=FStar.Tactics.NamedView.fsti(104,4-104,11)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(104,4-104,11); use=FStar.Tactics.NamedView.fsti(104,4-104,11)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Type @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_Type__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Tv_Refine (Term) Term)
(declare-fun Tm_refine_1c7ad8d12925c022661dbfe6bb0e51a3 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_Refine; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(105,4-105,13); use=FStar.Tactics.NamedView.fsti(105,4-105,13)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Tv_Refine @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Tv_Refine @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_Refine @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Tv_Refine))
  :named disc_equation_FStar.Tactics.NamedView.Tv_Refine))
; haseq for Tm_refine_1c7ad8d12925c022661dbfe6bb0e51a3
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Refine__item__b; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_1c7ad8d12925c022661dbfe6bb0e51a3))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_term_view)))
  :named haseqTm_refine_1c7ad8d12925c022661dbfe6bb0e51a3))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Refine__item__b; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(105,4-105,13); use=FStar.Tactics.NamedView.fsti(105,4-105,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_1c7ad8d12925c022661dbfe6bb0e51a3)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_term_view)
      ;; def=FStar.Tactics.NamedView.fsti(105,4-105,13); use=FStar.Tactics.NamedView.fsti(105,4-105,13)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Refine @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_1c7ad8d12925c022661dbfe6bb0e51a3))
    :qid refinement_interpretation_Tm_refine_1c7ad8d12925c022661dbfe6bb0e51a3))
  :named refinement_interpretation_Tm_refine_1c7ad8d12925c022661dbfe6bb0e51a3))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Refine__item__b; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_1c7ad8d12925c022661dbfe6bb0e51a3 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_1c7ad8d12925c022661dbfe6bb0e51a3))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_Refine; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(105,4-105,13); use=FStar.Tactics.NamedView.fsti(105,4-105,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_term_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Tv_Refine @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_Refine @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Tv_Refine))
  :named typing_FStar.Tactics.NamedView.uu___is_Tv_Refine))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_Refine? _}).
;   (* - Could not prove post-condition *) ~(Tv_Refine? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_Refine__item__b’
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
       (HasType @x0 Tm_refine_1c7ad8d12925c022661dbfe6bb0e51a3)
       ;; def=FStar.Tactics.NamedView.fsti(105,4-105,13); use=FStar.Tactics.NamedView.fsti(105,16-105,17)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(105,4-105,13); use=FStar.Tactics.NamedView.fsti(105,16-105,17)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Refine @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_Refine__item__b, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_Refine? _}).
;   (* - Could not prove post-condition *) ~(Tv_Refine? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_Refine__item__ref’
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
       (HasType @x0 Tm_refine_1c7ad8d12925c022661dbfe6bb0e51a3)
       ;; def=FStar.Tactics.NamedView.fsti(105,4-105,13); use=FStar.Tactics.NamedView.fsti(105,35-105,38)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(105,4-105,13); use=FStar.Tactics.NamedView.fsti(105,35-105,38)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Refine @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_Refine__item__ref, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Tv_Const (Term) Term)
(declare-fun Tm_refine_e43528237c88eee4c4a7209fbfece30a () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_Const; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(106,4-106,12); use=FStar.Tactics.NamedView.fsti(106,4-106,12)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Tv_Const @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Tv_Const @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_Const @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Tv_Const))
  :named disc_equation_FStar.Tactics.NamedView.Tv_Const))
; haseq for Tm_refine_e43528237c88eee4c4a7209fbfece30a
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Const__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_e43528237c88eee4c4a7209fbfece30a))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_term_view)))
  :named haseqTm_refine_e43528237c88eee4c4a7209fbfece30a))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Const__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(106,4-106,12); use=FStar.Tactics.NamedView.fsti(106,4-106,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_e43528237c88eee4c4a7209fbfece30a)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_term_view)
      ;; def=FStar.Tactics.NamedView.fsti(106,4-106,12); use=FStar.Tactics.NamedView.fsti(106,4-106,12)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Const @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_e43528237c88eee4c4a7209fbfece30a))
    :qid refinement_interpretation_Tm_refine_e43528237c88eee4c4a7209fbfece30a))
  :named refinement_interpretation_Tm_refine_e43528237c88eee4c4a7209fbfece30a))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Const__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_e43528237c88eee4c4a7209fbfece30a (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_e43528237c88eee4c4a7209fbfece30a))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_Const; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(106,4-106,12); use=FStar.Tactics.NamedView.fsti(106,4-106,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_term_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Tv_Const @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_Const @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Tv_Const))
  :named typing_FStar.Tactics.NamedView.uu___is_Tv_Const))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_Const? _}).
;   (* - Could not prove post-condition *) ~(Tv_Const? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_Const__item___0’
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
       (HasType @x0 Tm_refine_e43528237c88eee4c4a7209fbfece30a)
       ;; def=FStar.Tactics.NamedView.fsti(106,4-106,12); use=FStar.Tactics.NamedView.fsti(106,4-106,12)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(106,4-106,12); use=FStar.Tactics.NamedView.fsti(106,4-106,12)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Const @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_Const__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Tv_Uvar (Term) Term)
(declare-fun Tm_refine_2dfafc08974a66f04ebf362802f0a508 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_Uvar; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(107,4-107,11); use=FStar.Tactics.NamedView.fsti(107,4-107,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Tv_Uvar @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Tv_Uvar @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_Uvar @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Tv_Uvar))
  :named disc_equation_FStar.Tactics.NamedView.Tv_Uvar))
; haseq for Tm_refine_2dfafc08974a66f04ebf362802f0a508
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Uvar__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_2dfafc08974a66f04ebf362802f0a508))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_term_view)))
  :named haseqTm_refine_2dfafc08974a66f04ebf362802f0a508))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Uvar__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(107,4-107,11); use=FStar.Tactics.NamedView.fsti(107,4-107,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_2dfafc08974a66f04ebf362802f0a508)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_term_view)
      ;; def=FStar.Tactics.NamedView.fsti(107,4-107,11); use=FStar.Tactics.NamedView.fsti(107,4-107,11)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Uvar @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_2dfafc08974a66f04ebf362802f0a508))
    :qid refinement_interpretation_Tm_refine_2dfafc08974a66f04ebf362802f0a508))
  :named refinement_interpretation_Tm_refine_2dfafc08974a66f04ebf362802f0a508))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Uvar__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_2dfafc08974a66f04ebf362802f0a508 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_2dfafc08974a66f04ebf362802f0a508))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_Uvar; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(107,4-107,11); use=FStar.Tactics.NamedView.fsti(107,4-107,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_term_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Tv_Uvar @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_Uvar @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Tv_Uvar))
  :named typing_FStar.Tactics.NamedView.uu___is_Tv_Uvar))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_Uvar? _}).
;   (* - Could not prove post-condition *) ~(Tv_Uvar? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_Uvar__item___0’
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
       (HasType @x0 Tm_refine_2dfafc08974a66f04ebf362802f0a508)
       ;; def=FStar.Tactics.NamedView.fsti(107,4-107,11); use=FStar.Tactics.NamedView.fsti(107,4-107,11)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(107,4-107,11); use=FStar.Tactics.NamedView.fsti(107,4-107,11)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Uvar @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_Uvar__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_Uvar? _}).
;   (* - Could not prove post-condition *) ~(Tv_Uvar? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_Uvar__item___1’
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
       (HasType @x0 Tm_refine_2dfafc08974a66f04ebf362802f0a508)
       ;; def=FStar.Tactics.NamedView.fsti(107,4-107,11); use=FStar.Tactics.NamedView.fsti(107,4-107,11)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(107,4-107,11); use=FStar.Tactics.NamedView.fsti(107,4-107,11)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Uvar @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_Uvar__item___1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Tv_Let (Term) Term)
(declare-fun Tm_refine_580a83cfd5a14ce77506ef9a20b92d03 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_Let; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,4-108,10)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Tv_Let @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Tv_Let @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_Let @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Tv_Let))
  :named disc_equation_FStar.Tactics.NamedView.Tv_Let))
; haseq for Tm_refine_580a83cfd5a14ce77506ef9a20b92d03
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Let__item__recf; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_580a83cfd5a14ce77506ef9a20b92d03))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_term_view)))
  :named haseqTm_refine_580a83cfd5a14ce77506ef9a20b92d03))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Let__item__recf; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,4-108,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_580a83cfd5a14ce77506ef9a20b92d03)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_term_view)
      ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,4-108,10)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Let @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_580a83cfd5a14ce77506ef9a20b92d03))
    :qid refinement_interpretation_Tm_refine_580a83cfd5a14ce77506ef9a20b92d03))
  :named refinement_interpretation_Tm_refine_580a83cfd5a14ce77506ef9a20b92d03))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Let__item__recf; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_580a83cfd5a14ce77506ef9a20b92d03 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_580a83cfd5a14ce77506ef9a20b92d03))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_Let; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,4-108,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_term_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Tv_Let @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_Let @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Tv_Let))
  :named typing_FStar.Tactics.NamedView.uu___is_Tv_Let))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_Let? _}).
;   (* - Could not prove post-condition *) ~(Tv_Let? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_Let__item__recf’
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
       (HasType @x0 Tm_refine_580a83cfd5a14ce77506ef9a20b92d03)
       ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,16-108,20)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,16-108,20)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Let @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_Let__item__recf, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_Let? _}).
;   (* - Could not prove post-condition *) ~(Tv_Let? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_Let__item__attrs’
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
       (HasType @x0 Tm_refine_580a83cfd5a14ce77506ef9a20b92d03)
       ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,29-108,34)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,29-108,34)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Let @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_Let__item__attrs, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_Let? _}).
;   (* - Could not prove post-condition *) ~(Tv_Let? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_Let__item__b’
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
       (HasType @x0 Tm_refine_580a83cfd5a14ce77506ef9a20b92d03)
       ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,50-108,51)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,50-108,51)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Let @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_Let__item__b, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_Let? _}).
;   (* - Could not prove post-condition *) ~(Tv_Let? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_Let__item__def’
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
       (HasType @x0 Tm_refine_580a83cfd5a14ce77506ef9a20b92d03)
       ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,69-108,72)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,69-108,72)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Let @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_Let__item__def, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_Let? _}).
;   (* - Could not prove post-condition *) ~(Tv_Let? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_Let__item__body’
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
       (HasType @x0 Tm_refine_580a83cfd5a14ce77506ef9a20b92d03)
       ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,81-108,85)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(108,4-108,10); use=FStar.Tactics.NamedView.fsti(108,81-108,85)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Let @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_Let__item__body, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Tv_Match (Term) Term)
(declare-fun Tm_refine_0c31d3f32afa528dfef0b4e53409fe9f () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_Match; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(109,4-109,12); use=FStar.Tactics.NamedView.fsti(109,4-109,12)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Tv_Match @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Tv_Match @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_Match @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Tv_Match))
  :named disc_equation_FStar.Tactics.NamedView.Tv_Match))
; haseq for Tm_refine_0c31d3f32afa528dfef0b4e53409fe9f
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Match__item__scrutinee; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0c31d3f32afa528dfef0b4e53409fe9f))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_term_view)))
  :named haseqTm_refine_0c31d3f32afa528dfef0b4e53409fe9f))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Match__item__scrutinee; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(109,4-109,12); use=FStar.Tactics.NamedView.fsti(109,4-109,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_0c31d3f32afa528dfef0b4e53409fe9f)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_term_view)
      ;; def=FStar.Tactics.NamedView.fsti(109,4-109,12); use=FStar.Tactics.NamedView.fsti(109,4-109,12)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Match @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_0c31d3f32afa528dfef0b4e53409fe9f))
    :qid refinement_interpretation_Tm_refine_0c31d3f32afa528dfef0b4e53409fe9f))
  :named refinement_interpretation_Tm_refine_0c31d3f32afa528dfef0b4e53409fe9f))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_Match__item__scrutinee; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_0c31d3f32afa528dfef0b4e53409fe9f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0c31d3f32afa528dfef0b4e53409fe9f))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_Match; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(109,4-109,12); use=FStar.Tactics.NamedView.fsti(109,4-109,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_term_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Tv_Match @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_Match @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Tv_Match))
  :named typing_FStar.Tactics.NamedView.uu___is_Tv_Match))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_Match? _}).
;   (* - Could not prove post-condition *) ~(Tv_Match? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_Match__item__scrutinee’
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
       (HasType @x0 Tm_refine_0c31d3f32afa528dfef0b4e53409fe9f)
       ;; def=FStar.Tactics.NamedView.fsti(109,4-109,12); use=FStar.Tactics.NamedView.fsti(109,16-109,25)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(109,4-109,12); use=FStar.Tactics.NamedView.fsti(109,16-109,25)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Match @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_Match__item__scrutinee, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_Match? _}).
;   (* - Could not prove post-condition *) ~(Tv_Match? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_Match__item__ret’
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
       (HasType @x0 Tm_refine_0c31d3f32afa528dfef0b4e53409fe9f)
       ;; def=FStar.Tactics.NamedView.fsti(109,4-109,12); use=FStar.Tactics.NamedView.fsti(109,34-109,37)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(109,4-109,12); use=FStar.Tactics.NamedView.fsti(109,34-109,37)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Match @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_Match__item__ret, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_Match? _}).
;   (* - Could not prove post-condition *) ~(Tv_Match? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_Match__item__brs’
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
       (HasType @x0 Tm_refine_0c31d3f32afa528dfef0b4e53409fe9f)
       ;; def=FStar.Tactics.NamedView.fsti(109,4-109,12); use=FStar.Tactics.NamedView.fsti(109,73-109,76)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(109,4-109,12); use=FStar.Tactics.NamedView.fsti(109,73-109,76)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_Match @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_Match__item__brs, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Tv_AscribedT (Term) Term)
(declare-fun Tm_refine_4fe825d3c6fe2aa01d40d69b72618cd9 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_AscribedT; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(110,4-110,16); use=FStar.Tactics.NamedView.fsti(110,4-110,16)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Tv_AscribedT @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Tv_AscribedT @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_AscribedT @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Tv_AscribedT))
  :named disc_equation_FStar.Tactics.NamedView.Tv_AscribedT))
; haseq for Tm_refine_4fe825d3c6fe2aa01d40d69b72618cd9
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_AscribedT__item__e; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe825d3c6fe2aa01d40d69b72618cd9))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_term_view)))
  :named haseqTm_refine_4fe825d3c6fe2aa01d40d69b72618cd9))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_AscribedT__item__e; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(110,4-110,16); use=FStar.Tactics.NamedView.fsti(110,4-110,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe825d3c6fe2aa01d40d69b72618cd9)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_term_view)
      ;; def=FStar.Tactics.NamedView.fsti(110,4-110,16); use=FStar.Tactics.NamedView.fsti(110,4-110,16)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_AscribedT @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe825d3c6fe2aa01d40d69b72618cd9))
    :qid refinement_interpretation_Tm_refine_4fe825d3c6fe2aa01d40d69b72618cd9))
  :named refinement_interpretation_Tm_refine_4fe825d3c6fe2aa01d40d69b72618cd9))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_AscribedT__item__e; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_4fe825d3c6fe2aa01d40d69b72618cd9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe825d3c6fe2aa01d40d69b72618cd9))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_AscribedT; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(110,4-110,16); use=FStar.Tactics.NamedView.fsti(110,4-110,16)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_term_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Tv_AscribedT @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_AscribedT @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Tv_AscribedT))
  :named typing_FStar.Tactics.NamedView.uu___is_Tv_AscribedT))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_AscribedT? _}).
;   (* - Could not prove post-condition *) ~(Tv_AscribedT? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_AscribedT__item__e’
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
       (HasType @x0 Tm_refine_4fe825d3c6fe2aa01d40d69b72618cd9)
       ;; def=FStar.Tactics.NamedView.fsti(110,4-110,16); use=FStar.Tactics.NamedView.fsti(110,19-110,20)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(110,4-110,16); use=FStar.Tactics.NamedView.fsti(110,19-110,20)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_AscribedT @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_AscribedT__item__e, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_AscribedT? _}).
;   (* - Could not prove post-condition *) ~(Tv_AscribedT? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_AscribedT__item__t’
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
       (HasType @x0 Tm_refine_4fe825d3c6fe2aa01d40d69b72618cd9)
       ;; def=FStar.Tactics.NamedView.fsti(110,4-110,16); use=FStar.Tactics.NamedView.fsti(110,29-110,30)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(110,4-110,16); use=FStar.Tactics.NamedView.fsti(110,29-110,30)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_AscribedT @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_AscribedT__item__t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_AscribedT? _}).
;   (* - Could not prove post-condition *) ~(Tv_AscribedT? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_AscribedT__item__tac’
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
       (HasType @x0 Tm_refine_4fe825d3c6fe2aa01d40d69b72618cd9)
       ;; def=FStar.Tactics.NamedView.fsti(110,4-110,16); use=FStar.Tactics.NamedView.fsti(110,39-110,42)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(110,4-110,16); use=FStar.Tactics.NamedView.fsti(110,39-110,42)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_AscribedT @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_AscribedT__item__tac, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_AscribedT? _}).
;   (* - Could not prove post-condition *) ~(Tv_AscribedT? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_AscribedT__item__use_eq’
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
       (HasType @x0 Tm_refine_4fe825d3c6fe2aa01d40d69b72618cd9)
       ;; def=FStar.Tactics.NamedView.fsti(110,4-110,16); use=FStar.Tactics.NamedView.fsti(110,58-110,64)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(110,4-110,16); use=FStar.Tactics.NamedView.fsti(110,58-110,64)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_AscribedT @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_AscribedT__item__use_eq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Tv_AscribedC (Term) Term)
(declare-fun Tm_refine_188807386559837eacdc72e583387de0 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_AscribedC; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(111,4-111,16); use=FStar.Tactics.NamedView.fsti(111,4-111,16)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Tv_AscribedC @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Tv_AscribedC @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_AscribedC @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Tv_AscribedC))
  :named disc_equation_FStar.Tactics.NamedView.Tv_AscribedC))
; haseq for Tm_refine_188807386559837eacdc72e583387de0
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_AscribedC__item__e; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_188807386559837eacdc72e583387de0))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_term_view)))
  :named haseqTm_refine_188807386559837eacdc72e583387de0))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_AscribedC__item__e; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(111,4-111,16); use=FStar.Tactics.NamedView.fsti(111,4-111,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_188807386559837eacdc72e583387de0)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_term_view)
      ;; def=FStar.Tactics.NamedView.fsti(111,4-111,16); use=FStar.Tactics.NamedView.fsti(111,4-111,16)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_AscribedC @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_188807386559837eacdc72e583387de0))
    :qid refinement_interpretation_Tm_refine_188807386559837eacdc72e583387de0))
  :named refinement_interpretation_Tm_refine_188807386559837eacdc72e583387de0))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Tv_AscribedC__item__e; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_188807386559837eacdc72e583387de0 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_188807386559837eacdc72e583387de0))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Tv_AscribedC; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(111,4-111,16); use=FStar.Tactics.NamedView.fsti(111,4-111,16)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_term_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Tv_AscribedC @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Tv_AscribedC @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Tv_AscribedC))
  :named typing_FStar.Tactics.NamedView.uu___is_Tv_AscribedC))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_AscribedC? _}).
;   (* - Could not prove post-condition *) ~(Tv_AscribedC? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_AscribedC__item__e’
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
       (HasType @x0 Tm_refine_188807386559837eacdc72e583387de0)
       ;; def=FStar.Tactics.NamedView.fsti(111,4-111,16); use=FStar.Tactics.NamedView.fsti(111,19-111,20)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(111,4-111,16); use=FStar.Tactics.NamedView.fsti(111,19-111,20)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_AscribedC @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_AscribedC__item__e, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_AscribedC? _}).
;   (* - Could not prove post-condition *) ~(Tv_AscribedC? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_AscribedC__item__c’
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
       (HasType @x0 Tm_refine_188807386559837eacdc72e583387de0)
       ;; def=FStar.Tactics.NamedView.fsti(111,4-111,16); use=FStar.Tactics.NamedView.fsti(111,29-111,30)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(111,4-111,16); use=FStar.Tactics.NamedView.fsti(111,29-111,30)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_AscribedC @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_AscribedC__item__c, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_AscribedC? _}).
;   (* - Could not prove post-condition *) ~(Tv_AscribedC? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_AscribedC__item__tac’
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
       (HasType @x0 Tm_refine_188807386559837eacdc72e583387de0)
       ;; def=FStar.Tactics.NamedView.fsti(111,4-111,16); use=FStar.Tactics.NamedView.fsti(111,39-111,42)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(111,4-111,16); use=FStar.Tactics.NamedView.fsti(111,39-111,42)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_AscribedC @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_AscribedC__item__tac, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_term_view{Tv_AscribedC? _}).
;   (* - Could not prove post-condition *) ~(Tv_AscribedC? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Tv_AscribedC__item__use_eq’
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
       (HasType @x0 Tm_refine_188807386559837eacdc72e583387de0)
       ;; def=FStar.Tactics.NamedView.fsti(111,4-111,16); use=FStar.Tactics.NamedView.fsti(111,58-111,64)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(111,4-111,16); use=FStar.Tactics.NamedView.fsti(111,58-111,64)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Tv_AscribedC @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Tv_AscribedC__item__use_eq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Stubs.Reflection.V2.Data.ctor () Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Mkletbinding (Term Term Term Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mkletbinding_@lb_def (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mkletbinding_@lb_fv (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mkletbinding_@lb_typ (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mkletbinding_@lb_us (Term) Term)
; Constructor
(declare-fun
 FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload
 (Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@ctors (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@nm (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@params (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@typ (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@univs (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload (Term Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload_@isrec (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload_@lbs (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload (Term Term Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload_@nm (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload_@typ (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload_@univs (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Sg_Inductive (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Sg_Inductive_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Sg_Let (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Sg_Let_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Sg_Val (Term) Term)
; Projector
(declare-fun FStar.Tactics.NamedView.Sg_Val_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.Unk () Term)
; data constructor proxy: FStar.Tactics.NamedView.Unk
(declare-fun FStar.Tactics.NamedView.Unk@tok () Term)
(declare-fun FStar.Tactics.NamedView.binders () Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.letbinding () Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.named_sigelt_view () Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload () Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload () Term)
; Constructor
(declare-fun FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload () Term)
(declare-fun FStar.Tactics.NamedView.uu___is_Sg_Let (Term) Term)
(declare-fun Tm_refine_0c417824af864c5dfeb7045b84af008c () Term)
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Mkletbinding ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 600)
  (=
   __@x0
   (FStar.Tactics.NamedView.Mkletbinding
    (FStar.Tactics.NamedView.Mkletbinding_@lb_fv __@x0)
    (FStar.Tactics.NamedView.Mkletbinding_@lb_us __@x0)
    (FStar.Tactics.NamedView.Mkletbinding_@lb_typ __@x0)
    (FStar.Tactics.NamedView.Mkletbinding_@lb_def __@x0)))))
; Discriminator definition
(define-fun
  is-FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload
  ((__@x0 Term))
  Bool
 (and
  (= (Term_constr_id __@x0) 638)
  (=
   __@x0
   (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload
    (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@nm __@x0)
    (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@univs __@x0)
    (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@params __@x0)
    (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@typ __@x0)
    (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@ctors __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 633)
  (=
   __@x0
   (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload
    (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload_@isrec __@x0)
    (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload_@lbs __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 643)
  (=
   __@x0
   (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload
    (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload_@nm __@x0)
    (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload_@univs __@x0)
    (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload_@typ __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Sg_Inductive ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 653)
  (= __@x0 (FStar.Tactics.NamedView.Sg_Inductive (FStar.Tactics.NamedView.Sg_Inductive_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Sg_Let ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 648)
  (= __@x0 (FStar.Tactics.NamedView.Sg_Let (FStar.Tactics.NamedView.Sg_Let_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Sg_Val ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 658)
  (= __@x0 (FStar.Tactics.NamedView.Sg_Val (FStar.Tactics.NamedView.Sg_Val_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.NamedView.Unk ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 663) (= __@x0 FStar.Tactics.NamedView.Unk)))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.letbinding; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkletbinding; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(145,5-145,15); use=FStar.Tactics.NamedView.fsti(145,5-145,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 600 (Term_constr_id (FStar.Tactics.NamedView.Mkletbinding @x0 @x1 @x2 @x3)))
    :pattern ((FStar.Tactics.NamedView.Mkletbinding @x0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.Tactics.NamedView.Mkletbinding))
  :named constructor_distinct_FStar.Tactics.NamedView.Mkletbinding))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(164,4-164,16); use=FStar.Tactics.NamedView.fsti(164,4-164,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     638
     (Term_constr_id
      (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x0 @x1 @x2 @x3 @x4)))
    :pattern
     ((FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload))
  :named constructor_distinct_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(155,4-155,10); use=FStar.Tactics.NamedView.fsti(155,4-155,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 633 (Term_constr_id (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload @x0 @x1)))
    :pattern ((FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload @x0 @x1))
    :qid constructor_distinct_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload))
  :named constructor_distinct_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(172,4-172,10); use=FStar.Tactics.NamedView.fsti(172,4-172,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     643
     (Term_constr_id (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload @x0 @x1 @x2)))
    :pattern ((FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload @x0 @x1 @x2))
    :qid constructor_distinct_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload))
  :named constructor_distinct_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(164,4-164,16); use=FStar.Tactics.NamedView.fsti(164,4-164,16)
  (forall ((@x0 Term))
   (! (= 653 (Term_constr_id (FStar.Tactics.NamedView.Sg_Inductive @x0)))
    :pattern ((FStar.Tactics.NamedView.Sg_Inductive @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Sg_Inductive))
  :named constructor_distinct_FStar.Tactics.NamedView.Sg_Inductive))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(155,4-155,10); use=FStar.Tactics.NamedView.fsti(155,4-155,10)
  (forall ((@x0 Term))
   (! (= 648 (Term_constr_id (FStar.Tactics.NamedView.Sg_Let @x0)))
    :pattern ((FStar.Tactics.NamedView.Sg_Let @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Sg_Let))
  :named constructor_distinct_FStar.Tactics.NamedView.Sg_Let))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(172,4-172,10); use=FStar.Tactics.NamedView.fsti(172,4-172,10)
  (forall ((@x0 Term))
   (! (= 658 (Term_constr_id (FStar.Tactics.NamedView.Sg_Val @x0)))
    :pattern ((FStar.Tactics.NamedView.Sg_Val @x0))
    :qid constructor_distinct_FStar.Tactics.NamedView.Sg_Val))
  :named constructor_distinct_FStar.Tactics.NamedView.Sg_Val))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (= 663 (Term_constr_id FStar.Tactics.NamedView.Unk))
  :named constructor_distinct_FStar.Tactics.NamedView.Unk))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.letbinding; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkletbinding; Namespace FStar.Tactics.NamedView
(assert
 (! (= 594 (Term_constr_id FStar.Tactics.NamedView.letbinding))
  :named constructor_distinct_FStar.Tactics.NamedView.letbinding))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (= 627 (Term_constr_id FStar.Tactics.NamedView.named_sigelt_view))
  :named constructor_distinct_FStar.Tactics.NamedView.named_sigelt_view))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (= 617 (Term_constr_id FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload))
  :named constructor_distinct_FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (= 612 (Term_constr_id FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload))
  :named constructor_distinct_FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (= 622 (Term_constr_id FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload))
  :named constructor_distinct_FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.letbinding; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkletbinding; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(145,5-145,15); use=FStar.Tactics.NamedView.fsti(145,5-145,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Mkletbinding @x1 @x2 @x3 @x4)
      FStar.Tactics.NamedView.letbinding)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.fv)
      (HasTypeFuel @u0 @x2 (Prims.list U_zero FStar.Tactics.NamedView.univ_name))
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.Types.typ)
      (HasTypeFuel @u0 @x4 FStar.Tactics.NamedView.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Mkletbinding @x1 @x2 @x3 @x4)
       FStar.Tactics.NamedView.letbinding))
    :qid data_elim_FStar.Tactics.NamedView.Mkletbinding))
  :named data_elim_FStar.Tactics.NamedView.Mkletbinding))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(164,4-164,16); use=FStar.Tactics.NamedView.fsti(164,4-164,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x1 @x2 @x3 @x4 @x5)
      FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Stubs.Reflection.Types.name Dummy_value))
      (HasTypeFuel @u0 @x2 (Prims.list U_zero FStar.Tactics.NamedView.univ_name))
      (HasTypeFuel @u0 @x3 FStar.Tactics.NamedView.binders)
      (HasTypeFuel @u0 @x4 FStar.Stubs.Reflection.Types.typ)
      (HasTypeFuel @u0 @x5 (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.ctor))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x1 @x2 @x3 @x4 @x5)
       FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload))
    :qid data_elim_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload))
  :named data_elim_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(155,4-155,10); use=FStar.Tactics.NamedView.fsti(155,4-155,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload @x1 @x2)
      FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload)
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      (HasTypeFuel @u0 @x2 (Prims.list U_zero FStar.Tactics.NamedView.letbinding))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload @x1 @x2)
       FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload))
    :qid data_elim_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload))
  :named data_elim_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(172,4-172,10); use=FStar.Tactics.NamedView.fsti(172,4-172,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload @x1 @x2 @x3)
      FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Stubs.Reflection.Types.name Dummy_value))
      (HasTypeFuel @u0 @x2 (Prims.list U_zero FStar.Tactics.NamedView.univ_name))
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.Types.typ)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload @x1 @x2 @x3)
       FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload))
    :qid data_elim_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload))
  :named data_elim_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(164,4-164,16); use=FStar.Tactics.NamedView.fsti(164,4-164,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Sg_Inductive @x1)
      FStar.Tactics.NamedView.named_sigelt_view)
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Sg_Inductive @x1)
       FStar.Tactics.NamedView.named_sigelt_view))
    :qid data_elim_FStar.Tactics.NamedView.Sg_Inductive))
  :named data_elim_FStar.Tactics.NamedView.Sg_Inductive))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(155,4-155,10); use=FStar.Tactics.NamedView.fsti(155,4-155,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Sg_Let @x1)
      FStar.Tactics.NamedView.named_sigelt_view)
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Sg_Let @x1)
       FStar.Tactics.NamedView.named_sigelt_view))
    :qid data_elim_FStar.Tactics.NamedView.Sg_Let))
  :named data_elim_FStar.Tactics.NamedView.Sg_Let))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(172,4-172,10); use=FStar.Tactics.NamedView.fsti(172,4-172,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Sg_Val @x1)
      FStar.Tactics.NamedView.named_sigelt_view)
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Sg_Val @x1)
       FStar.Tactics.NamedView.named_sigelt_view))
    :qid data_elim_FStar.Tactics.NamedView.Sg_Val))
  :named data_elim_FStar.Tactics.NamedView.Sg_Val))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.letbinding; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkletbinding; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(145,5-145,15); use=FStar.Tactics.NamedView.fsti(145,5-145,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.fv)
      (HasTypeFuel @u0 @x2 (Prims.list U_zero FStar.Tactics.NamedView.univ_name))
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.Types.typ)
      (HasTypeFuel @u0 @x4 FStar.Tactics.NamedView.term))
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Mkletbinding @x1 @x2 @x3 @x4)
      FStar.Tactics.NamedView.letbinding))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Mkletbinding @x1 @x2 @x3 @x4)
       FStar.Tactics.NamedView.letbinding))
    :qid data_typing_intro_FStar.Tactics.NamedView.Mkletbinding@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Mkletbinding@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(164,4-164,16); use=FStar.Tactics.NamedView.fsti(164,4-164,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (FStar.Stubs.Reflection.Types.name Dummy_value))
      (HasTypeFuel @u0 @x2 (Prims.list U_zero FStar.Tactics.NamedView.univ_name))
      (HasTypeFuel @u0 @x3 FStar.Tactics.NamedView.binders)
      (HasTypeFuel @u0 @x4 FStar.Stubs.Reflection.Types.typ)
      (HasTypeFuel @u0 @x5 (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.ctor)))
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x1 @x2 @x3 @x4 @x5)
      FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x1 @x2 @x3 @x4 @x5)
       FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload))
    :qid data_typing_intro_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(155,4-155,10); use=FStar.Tactics.NamedView.fsti(155,4-155,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      (HasTypeFuel @u0 @x2 (Prims.list U_zero FStar.Tactics.NamedView.letbinding)))
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload @x1 @x2)
      FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload @x1 @x2)
       FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload))
    :qid data_typing_intro_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(172,4-172,10); use=FStar.Tactics.NamedView.fsti(172,4-172,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (FStar.Stubs.Reflection.Types.name Dummy_value))
      (HasTypeFuel @u0 @x2 (Prims.list U_zero FStar.Tactics.NamedView.univ_name))
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.Types.typ))
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload @x1 @x2 @x3)
      FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload @x1 @x2 @x3)
       FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload))
    :qid data_typing_intro_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(164,4-164,16); use=FStar.Tactics.NamedView.fsti(164,4-164,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload)
     (HasTypeFuel
      @u0
      (FStar.Tactics.NamedView.Sg_Inductive @x1)
      FStar.Tactics.NamedView.named_sigelt_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Sg_Inductive @x1)
       FStar.Tactics.NamedView.named_sigelt_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Sg_Inductive@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Sg_Inductive@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(155,4-155,10); use=FStar.Tactics.NamedView.fsti(155,4-155,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload)
     (HasTypeFuel @u0 (FStar.Tactics.NamedView.Sg_Let @x1) FStar.Tactics.NamedView.named_sigelt_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Sg_Let @x1)
       FStar.Tactics.NamedView.named_sigelt_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Sg_Let@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Sg_Let@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(172,4-172,10); use=FStar.Tactics.NamedView.fsti(172,4-172,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload)
     (HasTypeFuel @u0 (FStar.Tactics.NamedView.Sg_Val @x1) FStar.Tactics.NamedView.named_sigelt_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.NamedView.Sg_Val @x1)
       FStar.Tactics.NamedView.named_sigelt_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Sg_Val@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Sg_Val@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(178,4-178,7); use=FStar.Tactics.NamedView.fsti(178,4-178,7)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Tactics.NamedView.Unk FStar.Tactics.NamedView.named_sigelt_view)
    :pattern
     ((HasTypeFuel @u0 FStar.Tactics.NamedView.Unk FStar.Tactics.NamedView.named_sigelt_view))
    :qid data_typing_intro_FStar.Tactics.NamedView.Unk@tok))
  :named data_typing_intro_FStar.Tactics.NamedView.Unk@tok))
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Sg_Let; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(155,4-155,10); use=FStar.Tactics.NamedView.fsti(155,4-155,10)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Sg_Let @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Sg_Let @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Sg_Let @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Sg_Let))
  :named disc_equation_FStar.Tactics.NamedView.Sg_Let))
; equality for proxy
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.Unk@tok FStar.Tactics.NamedView.Unk)
  :named equality_tok_FStar.Tactics.NamedView.Unk@tok))
; Equation for FStar.Stubs.Reflection.V2.Data.ctor
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.ctor; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (=
   FStar.Stubs.Reflection.V2.Data.ctor
   (FStar.Pervasives.Native.tuple2
    U_zero
    U_zero
    (FStar.Stubs.Reflection.Types.name Dummy_value)
    FStar.Stubs.Reflection.Types.typ))
  :named equation_FStar.Stubs.Reflection.V2.Data.ctor))
; Equation for FStar.Tactics.NamedView.binders
;;; Fact-ids: Name FStar.Tactics.NamedView.binders; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.binders (Prims.list U_zero FStar.Tactics.NamedView.binder))
  :named equation_FStar.Tactics.NamedView.binders))
; inversion axiom
;;; Fact-ids: Name FStar.Tactics.NamedView.letbinding; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkletbinding; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(145,5-145,15); use=FStar.Tactics.NamedView.fsti(145,5-145,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.letbinding)
     (is-FStar.Tactics.NamedView.Mkletbinding @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.letbinding))
    :qid fuel_guarded_inversion_FStar.Tactics.NamedView.letbinding))
  :named fuel_guarded_inversion_FStar.Tactics.NamedView.letbinding))
; inversion axiom
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(154,5-154,22); use=FStar.Tactics.NamedView.fsti(154,5-154,22)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Tactics.NamedView.named_sigelt_view)
     (or
      (is-FStar.Tactics.NamedView.Sg_Let @x1)
      (is-FStar.Tactics.NamedView.Sg_Inductive @x1)
      (is-FStar.Tactics.NamedView.Sg_Val @x1)
      (is-FStar.Tactics.NamedView.Unk @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Tactics.NamedView.named_sigelt_view))
    :qid fuel_guarded_inversion_FStar.Tactics.NamedView.named_sigelt_view))
  :named fuel_guarded_inversion_FStar.Tactics.NamedView.named_sigelt_view))
; inversion axiom
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(164,4-164,16); use=FStar.Tactics.NamedView.fsti(164,4-164,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload)
     (is-FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x1))
    :pattern
     ((HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload))
    :qid fuel_guarded_inversion_FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload))
  :named fuel_guarded_inversion_FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload))
; inversion axiom
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(155,4-155,10); use=FStar.Tactics.NamedView.fsti(155,4-155,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload)
     (is-FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload))
    :qid fuel_guarded_inversion_FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload))
  :named fuel_guarded_inversion_FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload))
; inversion axiom
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(172,4-172,10); use=FStar.Tactics.NamedView.fsti(172,4-172,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload)
     (is-FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload))
    :qid fuel_guarded_inversion_FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload))
  :named fuel_guarded_inversion_FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.ctor; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.ctor (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.V2.Data.ctor))
; function token typing
;;; Fact-ids: Name FStar.Tactics.NamedView.binders; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.binders (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.binders))
; haseq for Tm_refine_0c417824af864c5dfeb7045b84af008c
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Sg_Let__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0c417824af864c5dfeb7045b84af008c))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_sigelt_view)))
  :named haseqTm_refine_0c417824af864c5dfeb7045b84af008c))
;;; Fact-ids: Name FStar.Tactics.NamedView.letbinding; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkletbinding; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.letbinding (Tm_type U_zero))
  :named kinding_FStar.Tactics.NamedView.letbinding@tok))
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.named_sigelt_view (Tm_type U_zero))
  :named kinding_FStar.Tactics.NamedView.named_sigelt_view@tok))
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload (Tm_type U_zero))
  :named kinding_FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload@tok))
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload (Tm_type U_zero))
  :named kinding_FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload@tok))
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload (Tm_type U_zero))
  :named kinding_FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload@tok))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.letbinding; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkletbinding; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(145,5-145,15); use=FStar.Tactics.NamedView.fsti(145,5-145,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Tactics.NamedView.Mkletbinding_@lb_def
      (FStar.Tactics.NamedView.Mkletbinding @x0 @x1 @x2 @x3))
     @x3)
    :pattern ((FStar.Tactics.NamedView.Mkletbinding @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Tactics.NamedView.Mkletbinding_@lb_def))
  :named projection_inverse_FStar.Tactics.NamedView.Mkletbinding_@lb_def))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.letbinding; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkletbinding; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(145,5-145,15); use=FStar.Tactics.NamedView.fsti(145,5-145,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Tactics.NamedView.Mkletbinding_@lb_fv
      (FStar.Tactics.NamedView.Mkletbinding @x0 @x1 @x2 @x3))
     @x0)
    :pattern ((FStar.Tactics.NamedView.Mkletbinding @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Tactics.NamedView.Mkletbinding_@lb_fv))
  :named projection_inverse_FStar.Tactics.NamedView.Mkletbinding_@lb_fv))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.letbinding; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkletbinding; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(145,5-145,15); use=FStar.Tactics.NamedView.fsti(145,5-145,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Tactics.NamedView.Mkletbinding_@lb_typ
      (FStar.Tactics.NamedView.Mkletbinding @x0 @x1 @x2 @x3))
     @x2)
    :pattern ((FStar.Tactics.NamedView.Mkletbinding @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Tactics.NamedView.Mkletbinding_@lb_typ))
  :named projection_inverse_FStar.Tactics.NamedView.Mkletbinding_@lb_typ))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.letbinding; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkletbinding; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(145,5-145,15); use=FStar.Tactics.NamedView.fsti(145,5-145,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Tactics.NamedView.Mkletbinding_@lb_us
      (FStar.Tactics.NamedView.Mkletbinding @x0 @x1 @x2 @x3))
     @x1)
    :pattern ((FStar.Tactics.NamedView.Mkletbinding @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Tactics.NamedView.Mkletbinding_@lb_us))
  :named projection_inverse_FStar.Tactics.NamedView.Mkletbinding_@lb_us))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(164,4-164,16); use=FStar.Tactics.NamedView.fsti(164,4-164,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@ctors
      (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x0 @x1 @x2 @x3 @x4))
     @x4)
    :pattern
     ((FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x0 @x1 @x2 @x3 @x4))
    :qid
     projection_inverse_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@ctors))
  :named
   projection_inverse_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@ctors))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(164,4-164,16); use=FStar.Tactics.NamedView.fsti(164,4-164,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@nm
      (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x0 @x1 @x2 @x3 @x4))
     @x0)
    :pattern
     ((FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@nm))
  :named projection_inverse_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@nm))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(164,4-164,16); use=FStar.Tactics.NamedView.fsti(164,4-164,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@params
      (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x0 @x1 @x2 @x3 @x4))
     @x2)
    :pattern
     ((FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x0 @x1 @x2 @x3 @x4))
    :qid
     projection_inverse_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@params))
  :named
   projection_inverse_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@params))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(164,4-164,16); use=FStar.Tactics.NamedView.fsti(164,4-164,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@typ
      (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x0 @x1 @x2 @x3 @x4))
     @x3)
    :pattern
     ((FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@typ))
  :named projection_inverse_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@typ))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(164,4-164,16); use=FStar.Tactics.NamedView.fsti(164,4-164,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@univs
      (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x0 @x1 @x2 @x3 @x4))
     @x1)
    :pattern
     ((FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x0 @x1 @x2 @x3 @x4))
    :qid
     projection_inverse_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@univs))
  :named
   projection_inverse_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload_@univs))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(155,4-155,10); use=FStar.Tactics.NamedView.fsti(155,4-155,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload_@isrec
      (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload @x0 @x1))
     @x0)
    :pattern ((FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload @x0 @x1))
    :qid projection_inverse_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload_@isrec))
  :named projection_inverse_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload_@isrec))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(155,4-155,10); use=FStar.Tactics.NamedView.fsti(155,4-155,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload_@lbs
      (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload @x0 @x1))
     @x1)
    :pattern ((FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload @x0 @x1))
    :qid projection_inverse_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload_@lbs))
  :named projection_inverse_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload_@lbs))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(172,4-172,10); use=FStar.Tactics.NamedView.fsti(172,4-172,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload_@nm
      (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload @x0 @x1 @x2))
     @x0)
    :pattern ((FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload @x0 @x1 @x2))
    :qid projection_inverse_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload_@nm))
  :named projection_inverse_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload_@nm))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(172,4-172,10); use=FStar.Tactics.NamedView.fsti(172,4-172,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload_@typ
      (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload @x0 @x1 @x2))
     @x2)
    :pattern ((FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload @x0 @x1 @x2))
    :qid projection_inverse_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload_@typ))
  :named projection_inverse_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload_@typ))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(172,4-172,10); use=FStar.Tactics.NamedView.fsti(172,4-172,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload_@univs
      (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload @x0 @x1 @x2))
     @x1)
    :pattern ((FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload @x0 @x1 @x2))
    :qid projection_inverse_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload_@univs))
  :named projection_inverse_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload_@univs))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(164,4-164,16); use=FStar.Tactics.NamedView.fsti(164,4-164,16)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Sg_Inductive_@_0 (FStar.Tactics.NamedView.Sg_Inductive @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Sg_Inductive @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Sg_Inductive_@_0))
  :named projection_inverse_FStar.Tactics.NamedView.Sg_Inductive_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(155,4-155,10); use=FStar.Tactics.NamedView.fsti(155,4-155,10)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Sg_Let_@_0 (FStar.Tactics.NamedView.Sg_Let @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Sg_Let @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Sg_Let_@_0))
  :named projection_inverse_FStar.Tactics.NamedView.Sg_Let_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(172,4-172,10); use=FStar.Tactics.NamedView.fsti(172,4-172,10)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.NamedView.Sg_Val_@_0 (FStar.Tactics.NamedView.Sg_Val @x0)) @x0)
    :pattern ((FStar.Tactics.NamedView.Sg_Val @x0))
    :qid projection_inverse_FStar.Tactics.NamedView.Sg_Val_@_0))
  :named projection_inverse_FStar.Tactics.NamedView.Sg_Val_@_0))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Sg_Let__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(155,4-155,10); use=FStar.Tactics.NamedView.fsti(155,4-155,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_0c417824af864c5dfeb7045b84af008c)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_sigelt_view)
      ;; def=FStar.Tactics.NamedView.fsti(155,4-155,10); use=FStar.Tactics.NamedView.fsti(155,4-155,10)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Sg_Let @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_0c417824af864c5dfeb7045b84af008c))
    :qid refinement_interpretation_Tm_refine_0c417824af864c5dfeb7045b84af008c))
  :named refinement_interpretation_Tm_refine_0c417824af864c5dfeb7045b84af008c))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Sg_Let__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_0c417824af864c5dfeb7045b84af008c (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0c417824af864c5dfeb7045b84af008c))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.letbinding; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mkletbinding; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(145,5-145,15); use=FStar.Tactics.NamedView.fsti(145,5-145,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Mkletbinding @x1 @x2 @x3 @x4)
      FStar.Tactics.NamedView.letbinding)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.NamedView.Mkletbinding @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.NamedView.Mkletbinding @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Tactics.NamedView.Mkletbinding @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Tactics.NamedView.Mkletbinding @x1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Mkletbinding @x1 @x2 @x3 @x4)
       FStar.Tactics.NamedView.letbinding))
    :qid subterm_ordering_FStar.Tactics.NamedView.Mkletbinding))
  :named subterm_ordering_FStar.Tactics.NamedView.Mkletbinding))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(164,4-164,16); use=FStar.Tactics.NamedView.fsti(164,4-164,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x1 @x2 @x3 @x4 @x5)
      FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload @x1 @x2 @x3 @x4 @x5)
       FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload))
    :qid subterm_ordering_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload))
  :named subterm_ordering_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(155,4-155,10); use=FStar.Tactics.NamedView.fsti(155,4-155,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload @x1 @x2)
      FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload @x1 @x2)
       FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload))
    :qid subterm_ordering_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload))
  :named subterm_ordering_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(172,4-172,10); use=FStar.Tactics.NamedView.fsti(172,4-172,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload @x1 @x2 @x3)
      FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload @x1 @x2 @x3)
       FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload))
    :qid subterm_ordering_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload))
  :named subterm_ordering_FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(164,4-164,16); use=FStar.Tactics.NamedView.fsti(164,4-164,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Sg_Inductive @x1)
      FStar.Tactics.NamedView.named_sigelt_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.NamedView.Sg_Inductive @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Sg_Inductive @x1)
       FStar.Tactics.NamedView.named_sigelt_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Sg_Inductive))
  :named subterm_ordering_FStar.Tactics.NamedView.Sg_Inductive))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(155,4-155,10); use=FStar.Tactics.NamedView.fsti(155,4-155,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Sg_Let @x1)
      FStar.Tactics.NamedView.named_sigelt_view)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.Tactics.NamedView.Sg_Let @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Sg_Let @x1)
       FStar.Tactics.NamedView.named_sigelt_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Sg_Let))
  :named subterm_ordering_FStar.Tactics.NamedView.Sg_Let))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(172,4-172,10); use=FStar.Tactics.NamedView.fsti(172,4-172,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.NamedView.Sg_Val @x1)
      FStar.Tactics.NamedView.named_sigelt_view)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.Tactics.NamedView.Sg_Val @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.NamedView.Sg_Val @x1)
       FStar.Tactics.NamedView.named_sigelt_view))
    :qid subterm_ordering_FStar.Tactics.NamedView.Sg_Val))
  :named subterm_ordering_FStar.Tactics.NamedView.Sg_Val))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.ctor; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.ctor (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.V2.Data.ctor))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.binders; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.binders (Tm_type U_zero))
  :named typing_FStar.Tactics.NamedView.binders))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Sg_Let; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(155,4-155,10); use=FStar.Tactics.NamedView.fsti(155,4-155,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_sigelt_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Sg_Let @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Sg_Let @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Sg_Let))
  :named typing_FStar.Tactics.NamedView.uu___is_Sg_Let))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Let__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Inductive__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Mknamed_sigelt_view__Sg_Val__payload; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.named_sigelt_view; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Let; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Inductive; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Sg_Val; Namespace FStar.Tactics.NamedView; Name FStar.Tactics.NamedView.Unk; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.Unk@tok FStar.Tactics.NamedView.named_sigelt_view)
  :named typing_tok_FStar.Tactics.NamedView.Unk@tok))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_sigelt_view{Sg_Let? _}).
;   (* - Could not prove post-condition *) ~(Sg_Let? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Sg_Let__item___0’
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
       (HasType @x0 Tm_refine_0c417824af864c5dfeb7045b84af008c)
       ;; def=FStar.Tactics.NamedView.fsti(155,4-155,10); use=FStar.Tactics.NamedView.fsti(155,4-155,10)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(155,4-155,10); use=FStar.Tactics.NamedView.fsti(155,4-155,10)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Sg_Let @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Sg_Let__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Sg_Inductive (Term) Term)
(declare-fun Tm_refine_452c9c8e2825a8035099cf4978a670c1 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Sg_Inductive; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(164,4-164,16); use=FStar.Tactics.NamedView.fsti(164,4-164,16)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Sg_Inductive @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Sg_Inductive @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Sg_Inductive @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Sg_Inductive))
  :named disc_equation_FStar.Tactics.NamedView.Sg_Inductive))
; haseq for Tm_refine_452c9c8e2825a8035099cf4978a670c1
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Sg_Inductive__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_452c9c8e2825a8035099cf4978a670c1))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_sigelt_view)))
  :named haseqTm_refine_452c9c8e2825a8035099cf4978a670c1))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Sg_Inductive__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(164,4-164,16); use=FStar.Tactics.NamedView.fsti(164,4-164,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_452c9c8e2825a8035099cf4978a670c1)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_sigelt_view)
      ;; def=FStar.Tactics.NamedView.fsti(164,4-164,16); use=FStar.Tactics.NamedView.fsti(164,4-164,16)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Sg_Inductive @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_452c9c8e2825a8035099cf4978a670c1))
    :qid refinement_interpretation_Tm_refine_452c9c8e2825a8035099cf4978a670c1))
  :named refinement_interpretation_Tm_refine_452c9c8e2825a8035099cf4978a670c1))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Sg_Inductive__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_452c9c8e2825a8035099cf4978a670c1 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_452c9c8e2825a8035099cf4978a670c1))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Sg_Inductive; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(164,4-164,16); use=FStar.Tactics.NamedView.fsti(164,4-164,16)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_sigelt_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Sg_Inductive @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Sg_Inductive @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Sg_Inductive))
  :named typing_FStar.Tactics.NamedView.uu___is_Sg_Inductive))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_sigelt_view{Sg_Inductive? _}).
;   (* - Could not prove post-condition *) ~(Sg_Inductive? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Sg_Inductive__item___0’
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
       (HasType @x0 Tm_refine_452c9c8e2825a8035099cf4978a670c1)
       ;; def=FStar.Tactics.NamedView.fsti(164,4-164,16); use=FStar.Tactics.NamedView.fsti(164,4-164,16)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(164,4-164,16); use=FStar.Tactics.NamedView.fsti(164,4-164,16)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Sg_Inductive @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Sg_Inductive__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.NamedView.uu___is_Sg_Val (Term) Term)
(declare-fun Tm_refine_ca9b00c9dce34c559545c63ba449a355 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Sg_Val; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(172,4-172,10); use=FStar.Tactics.NamedView.fsti(172,4-172,10)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.NamedView.uu___is_Sg_Val @x0)
     (BoxBool (is-FStar.Tactics.NamedView.Sg_Val @x0)))
    :pattern ((FStar.Tactics.NamedView.uu___is_Sg_Val @x0))
    :qid disc_equation_FStar.Tactics.NamedView.Sg_Val))
  :named disc_equation_FStar.Tactics.NamedView.Sg_Val))
; haseq for Tm_refine_ca9b00c9dce34c559545c63ba449a355
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Sg_Val__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_ca9b00c9dce34c559545c63ba449a355))
   (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.named_sigelt_view)))
  :named haseqTm_refine_ca9b00c9dce34c559545c63ba449a355))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Sg_Val__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(172,4-172,10); use=FStar.Tactics.NamedView.fsti(172,4-172,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_ca9b00c9dce34c559545c63ba449a355)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.named_sigelt_view)
      ;; def=FStar.Tactics.NamedView.fsti(172,4-172,10); use=FStar.Tactics.NamedView.fsti(172,4-172,10)
      (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Sg_Val @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_ca9b00c9dce34c559545c63ba449a355))
    :qid refinement_interpretation_Tm_refine_ca9b00c9dce34c559545c63ba449a355))
  :named refinement_interpretation_Tm_refine_ca9b00c9dce34c559545c63ba449a355))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.NamedView.__proj__Sg_Val__item___0; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType Tm_refine_ca9b00c9dce34c559545c63ba449a355 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_ca9b00c9dce34c559545c63ba449a355))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.uu___is_Sg_Val; Namespace FStar.Tactics.NamedView
(assert
 (! ;; def=FStar.Tactics.NamedView.fsti(172,4-172,10); use=FStar.Tactics.NamedView.fsti(172,4-172,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.named_sigelt_view)
     (HasType (FStar.Tactics.NamedView.uu___is_Sg_Val @x0) Prims.bool))
    :pattern ((FStar.Tactics.NamedView.uu___is_Sg_Val @x0))
    :qid typing_FStar.Tactics.NamedView.uu___is_Sg_Val))
  :named typing_FStar.Tactics.NamedView.uu___is_Sg_Val))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Tactics.NamedView.named_sigelt_view{Sg_Val? _}).
;   (* - Could not prove post-condition *) ~(Sg_Val? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Sg_Val__item___0’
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
       (HasType @x0 Tm_refine_ca9b00c9dce34c559545c63ba449a355)
       ;; def=FStar.Tactics.NamedView.fsti(172,4-172,10); use=FStar.Tactics.NamedView.fsti(172,4-172,10)
       (not
        ;; def=FStar.Tactics.NamedView.fsti(172,4-172,10); use=FStar.Tactics.NamedView.fsti(172,4-172,10)
        (BoxBool_proj_0 (FStar.Tactics.NamedView.uu___is_Sg_Val @x0))))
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

; QUERY ID: (FStar.Tactics.NamedView.__proj__Sg_Val__item___0, 1)
; STATUS: unsat
