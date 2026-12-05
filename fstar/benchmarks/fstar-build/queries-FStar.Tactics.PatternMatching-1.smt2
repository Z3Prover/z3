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
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple3 (Universe Universe Universe Term Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple3@tok (Universe Universe Universe) Term)
(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Stubs.Reflection.Types.term () Term)
(declare-fun FStar.Stubs.Reflection.Types.typ () Term)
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
(declare-fun FStar.Tactics.NamedView.term () Term)
; Constructor
(declare-fun FStar.Tactics.PatternMatching.Failure (Universe Term Term) Term)
; Projector
(declare-fun FStar.Tactics.PatternMatching.Failure_@0 (Term) Universe)
; Projector
(declare-fun FStar.Tactics.PatternMatching.Failure_@_0 (Term) Term)
; Projector
(declare-fun FStar.Tactics.PatternMatching.Failure_@a (Term) Term)
; Constructor
(declare-fun FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder (Term) Term)
; Projector
(declare-fun FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.PatternMatching.NameMismatch (Term) Term)
; Projector
(declare-fun FStar.Tactics.PatternMatching.NameMismatch_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.PatternMatching.NonLinearMismatch (Term) Term)
; Projector
(declare-fun FStar.Tactics.PatternMatching.NonLinearMismatch_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.PatternMatching.PApp (Term Term) Term)
; Projector
(declare-fun FStar.Tactics.PatternMatching.PApp_@arg (Term) Term)
; Projector
(declare-fun FStar.Tactics.PatternMatching.PApp_@hd (Term) Term)
; Constructor
(declare-fun FStar.Tactics.PatternMatching.PQn (Term) Term)
; Projector
(declare-fun FStar.Tactics.PatternMatching.PQn_@qn (Term) Term)
; Constructor
(declare-fun FStar.Tactics.PatternMatching.PType () Term)
; data constructor proxy: FStar.Tactics.PatternMatching.PType
(declare-fun FStar.Tactics.PatternMatching.PType@tok () Term)
; Constructor
(declare-fun FStar.Tactics.PatternMatching.PVar (Term) Term)
; Projector
(declare-fun FStar.Tactics.PatternMatching.PVar_@name (Term) Term)
; Constructor
(declare-fun FStar.Tactics.PatternMatching.SimpleMismatch (Term) Term)
; Projector
(declare-fun FStar.Tactics.PatternMatching.SimpleMismatch_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.PatternMatching.Success (Universe Term Term) Term)
; Projector
(declare-fun FStar.Tactics.PatternMatching.Success_@0 (Term) Universe)
; Projector
(declare-fun FStar.Tactics.PatternMatching.Success_@_0 (Term) Term)
; Projector
(declare-fun FStar.Tactics.PatternMatching.Success_@a (Term) Term)
; Constructor
(declare-fun FStar.Tactics.PatternMatching.UnsupportedTermInPattern (Term) Term)
; Projector
(declare-fun FStar.Tactics.PatternMatching.UnsupportedTermInPattern_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Tactics.PatternMatching.match_exception () Term)
; Constructor
(declare-fun FStar.Tactics.PatternMatching.match_res (Universe Term) Term)
; token
(declare-fun FStar.Tactics.PatternMatching.match_res@tok (Universe) Term)
; Constructor
(declare-fun FStar.Tactics.PatternMatching.pattern () Term)
(declare-fun FStar.Tactics.PatternMatching.qn (Dummy_sort) Term)
(declare-fun FStar.Tactics.PatternMatching.uu___is_Failure (Universe Term Term) Term)
(declare-fun FStar.Tactics.PatternMatching.uu___is_Success (Universe Term Term) Term)
(declare-fun FStar.Tactics.PatternMatching.varname (Dummy_sort) Term)
; Constructor
(declare-fun FStar.Tactics.V2.Derived.Goal_not_trivial () Term)
; Constructor base
(declare-fun FStar.Tactics.V2.Derived.Goal_not_trivial@base () Term)
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d (Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.string () Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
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
(define-fun is-FStar.Stubs.Tactics.Common.NotAListLiteral ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 102) (= __@x0 FStar.Stubs.Tactics.Common.NotAListLiteral)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.SKIP ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 117) (= __@x0 FStar.Stubs.Tactics.Common.SKIP)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.Stop ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 121) (= __@x0 FStar.Stubs.Tactics.Common.Stop)))
; Discriminator definition
(define-fun is-FStar.Tactics.PatternMatching.Failure ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 308)
  (=
   __@x0
   (FStar.Tactics.PatternMatching.Failure
    (FStar.Tactics.PatternMatching.Failure_@0 __@x0)
    (FStar.Tactics.PatternMatching.Failure_@a __@x0)
    (FStar.Tactics.PatternMatching.Failure_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 247)
  (=
   __@x0
   (FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder
    (FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.PatternMatching.NameMismatch ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 227)
  (=
   __@x0
   (FStar.Tactics.PatternMatching.NameMismatch
    (FStar.Tactics.PatternMatching.NameMismatch_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.PatternMatching.NonLinearMismatch ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 237)
  (=
   __@x0
   (FStar.Tactics.PatternMatching.NonLinearMismatch
    (FStar.Tactics.PatternMatching.NonLinearMismatch_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.PatternMatching.PApp ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 180)
  (=
   __@x0
   (FStar.Tactics.PatternMatching.PApp
    (FStar.Tactics.PatternMatching.PApp_@hd __@x0)
    (FStar.Tactics.PatternMatching.PApp_@arg __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.PatternMatching.PQn ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 173)
  (= __@x0 (FStar.Tactics.PatternMatching.PQn (FStar.Tactics.PatternMatching.PQn_@qn __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.PatternMatching.PType ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 178) (= __@x0 FStar.Tactics.PatternMatching.PType)))
; Discriminator definition
(define-fun is-FStar.Tactics.PatternMatching.PVar ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 168)
  (= __@x0 (FStar.Tactics.PatternMatching.PVar (FStar.Tactics.PatternMatching.PVar_@name __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.PatternMatching.SimpleMismatch ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 232)
  (=
   __@x0
   (FStar.Tactics.PatternMatching.SimpleMismatch
    (FStar.Tactics.PatternMatching.SimpleMismatch_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.PatternMatching.Success ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 303)
  (=
   __@x0
   (FStar.Tactics.PatternMatching.Success
    (FStar.Tactics.PatternMatching.Success_@0 __@x0)
    (FStar.Tactics.PatternMatching.Success_@a __@x0)
    (FStar.Tactics.PatternMatching.Success_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.PatternMatching.UnsupportedTermInPattern ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 242)
  (=
   __@x0
   (FStar.Tactics.PatternMatching.UnsupportedTermInPattern
    (FStar.Tactics.PatternMatching.UnsupportedTermInPattern_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Tactics.V2.Derived.Goal_not_trivial ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 112) (= __@x0 FStar.Tactics.V2.Derived.Goal_not_trivial)))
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
; Assumption: FStar.Tactics.PatternMatching.pattern__uu___haseq
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern__uu___haseq; Namespace FStar.Tactics.PatternMatching
(assert
 (! (Valid (Prims.hasEq U_zero FStar.Tactics.PatternMatching.pattern))
  :named assumption_FStar.Tactics.PatternMatching.pattern__uu___haseq))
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
; Constructor base
;;; Fact-ids: Name FStar.Tactics.V2.Derived.Goal_not_trivial; Namespace FStar.Tactics.V2.Derived
(assert
 (! (implies
   (is-FStar.Tactics.V2.Derived.Goal_not_trivial FStar.Tactics.V2.Derived.Goal_not_trivial)
   (= FStar.Tactics.V2.Derived.Goal_not_trivial FStar.Tactics.V2.Derived.Goal_not_trivial@base))
  :named constructor_base_FStar.Tactics.V2.Derived.Goal_not_trivial))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 125 (Term_constr_id (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple2))
  :named constructor_distinct_FStar.Pervasives.Native.tuple2))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 110 (Term_constr_id FStar.Stubs.Reflection.Types.term))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.term))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_res; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Success; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Failure; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(244,2-244,9); use=FStar.Tactics.PatternMatching.fst(244,2-244,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 308 (Term_constr_id (FStar.Tactics.PatternMatching.Failure @u0 @x1 @x2)))
    :pattern ((FStar.Tactics.PatternMatching.Failure @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Tactics.PatternMatching.Failure))
  :named constructor_distinct_FStar.Tactics.PatternMatching.Failure))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(199,2-199,29); use=FStar.Tactics.PatternMatching.fst(199,2-199,29)
  (forall ((@x0 Term))
   (! (= 247 (Term_constr_id (FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder @x0)))
    :pattern ((FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder @x0))
    :qid constructor_distinct_FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder))
  :named constructor_distinct_FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(195,2-195,14); use=FStar.Tactics.PatternMatching.fst(195,2-195,14)
  (forall ((@x0 Term))
   (! (= 227 (Term_constr_id (FStar.Tactics.PatternMatching.NameMismatch @x0)))
    :pattern ((FStar.Tactics.PatternMatching.NameMismatch @x0))
    :qid constructor_distinct_FStar.Tactics.PatternMatching.NameMismatch))
  :named constructor_distinct_FStar.Tactics.PatternMatching.NameMismatch))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(197,2-197,19); use=FStar.Tactics.PatternMatching.fst(197,2-197,19)
  (forall ((@x0 Term))
   (! (= 237 (Term_constr_id (FStar.Tactics.PatternMatching.NonLinearMismatch @x0)))
    :pattern ((FStar.Tactics.PatternMatching.NonLinearMismatch @x0))
    :qid constructor_distinct_FStar.Tactics.PatternMatching.NonLinearMismatch))
  :named constructor_distinct_FStar.Tactics.PatternMatching.NonLinearMismatch))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(169,2-169,6); use=FStar.Tactics.PatternMatching.fst(169,2-169,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 180 (Term_constr_id (FStar.Tactics.PatternMatching.PApp @x0 @x1)))
    :pattern ((FStar.Tactics.PatternMatching.PApp @x0 @x1))
    :qid constructor_distinct_FStar.Tactics.PatternMatching.PApp))
  :named constructor_distinct_FStar.Tactics.PatternMatching.PApp))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(167,2-167,5); use=FStar.Tactics.PatternMatching.fst(167,2-167,5)
  (forall ((@x0 Term))
   (! (= 173 (Term_constr_id (FStar.Tactics.PatternMatching.PQn @x0)))
    :pattern ((FStar.Tactics.PatternMatching.PQn @x0))
    :qid constructor_distinct_FStar.Tactics.PatternMatching.PQn))
  :named constructor_distinct_FStar.Tactics.PatternMatching.PQn))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! (= 178 (Term_constr_id FStar.Tactics.PatternMatching.PType))
  :named constructor_distinct_FStar.Tactics.PatternMatching.PType))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(166,2-166,6); use=FStar.Tactics.PatternMatching.fst(166,2-166,6)
  (forall ((@x0 Term))
   (! (= 168 (Term_constr_id (FStar.Tactics.PatternMatching.PVar @x0)))
    :pattern ((FStar.Tactics.PatternMatching.PVar @x0))
    :qid constructor_distinct_FStar.Tactics.PatternMatching.PVar))
  :named constructor_distinct_FStar.Tactics.PatternMatching.PVar))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(196,2-196,16); use=FStar.Tactics.PatternMatching.fst(196,2-196,16)
  (forall ((@x0 Term))
   (! (= 232 (Term_constr_id (FStar.Tactics.PatternMatching.SimpleMismatch @x0)))
    :pattern ((FStar.Tactics.PatternMatching.SimpleMismatch @x0))
    :qid constructor_distinct_FStar.Tactics.PatternMatching.SimpleMismatch))
  :named constructor_distinct_FStar.Tactics.PatternMatching.SimpleMismatch))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_res; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Success; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Failure; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(243,2-243,9); use=FStar.Tactics.PatternMatching.fst(243,2-243,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 303 (Term_constr_id (FStar.Tactics.PatternMatching.Success @u0 @x1 @x2)))
    :pattern ((FStar.Tactics.PatternMatching.Success @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Tactics.PatternMatching.Success))
  :named constructor_distinct_FStar.Tactics.PatternMatching.Success))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(198,2-198,26); use=FStar.Tactics.PatternMatching.fst(198,2-198,26)
  (forall ((@x0 Term))
   (! (= 242 (Term_constr_id (FStar.Tactics.PatternMatching.UnsupportedTermInPattern @x0)))
    :pattern ((FStar.Tactics.PatternMatching.UnsupportedTermInPattern @x0))
    :qid constructor_distinct_FStar.Tactics.PatternMatching.UnsupportedTermInPattern))
  :named constructor_distinct_FStar.Tactics.PatternMatching.UnsupportedTermInPattern))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! (= 221 (Term_constr_id FStar.Tactics.PatternMatching.match_exception))
  :named constructor_distinct_FStar.Tactics.PatternMatching.match_exception))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_res; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Success; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Failure; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(242,10-242,19); use=FStar.Tactics.PatternMatching.fst(242,10-242,19)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 296 (Term_constr_id (FStar.Tactics.PatternMatching.match_res @u0 @x1)))
    :pattern ((FStar.Tactics.PatternMatching.match_res @u0 @x1))
    :qid constructor_distinct_FStar.Tactics.PatternMatching.match_res))
  :named constructor_distinct_FStar.Tactics.PatternMatching.match_res))
; Constructor distinct
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! (= 162 (Term_constr_id FStar.Tactics.PatternMatching.pattern))
  :named constructor_distinct_FStar.Tactics.PatternMatching.pattern))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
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
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_res; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Success; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Failure; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(244,2-244,9); use=FStar.Tactics.PatternMatching.fst(244,2-244,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.PatternMatching.Failure @u1 @x2 @x3)
      (FStar.Tactics.PatternMatching.match_res @u1 @x4))
     (and
      (HasTypeFuel @u0 @x4 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 FStar.Tactics.PatternMatching.match_exception)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.PatternMatching.Failure @u1 @x2 @x3)
       (FStar.Tactics.PatternMatching.match_res @u1 @x4)))
    :qid data_elim_FStar.Tactics.PatternMatching.Failure))
  :named data_elim_FStar.Tactics.PatternMatching.Failure))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(199,2-199,29); use=FStar.Tactics.PatternMatching.fst(199,2-199,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder @x1)
      FStar.Tactics.PatternMatching.match_exception)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.typ))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder @x1)
       FStar.Tactics.PatternMatching.match_exception))
    :qid data_elim_FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder))
  :named data_elim_FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(195,2-195,14); use=FStar.Tactics.PatternMatching.fst(195,2-195,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.PatternMatching.NameMismatch @x1)
      FStar.Tactics.PatternMatching.match_exception)
     (HasTypeFuel
      @u0
      @x1
      (FStar.Pervasives.Native.tuple2
       U_zero
       U_zero
       (FStar.Tactics.PatternMatching.qn Dummy_value)
       (FStar.Tactics.PatternMatching.qn Dummy_value))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.PatternMatching.NameMismatch @x1)
       FStar.Tactics.PatternMatching.match_exception))
    :qid data_elim_FStar.Tactics.PatternMatching.NameMismatch))
  :named data_elim_FStar.Tactics.PatternMatching.NameMismatch))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(197,2-197,19); use=FStar.Tactics.PatternMatching.fst(197,2-197,19)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.PatternMatching.NonLinearMismatch @x1)
      FStar.Tactics.PatternMatching.match_exception)
     (HasTypeFuel
      @u0
      @x1
      (FStar.Pervasives.Native.tuple3
       U_zero
       U_zero
       U_zero
       (FStar.Tactics.PatternMatching.varname Dummy_value)
       FStar.Tactics.NamedView.term
       FStar.Tactics.NamedView.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.PatternMatching.NonLinearMismatch @x1)
       FStar.Tactics.PatternMatching.match_exception))
    :qid data_elim_FStar.Tactics.PatternMatching.NonLinearMismatch))
  :named data_elim_FStar.Tactics.PatternMatching.NonLinearMismatch))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(169,2-169,6); use=FStar.Tactics.PatternMatching.fst(169,2-169,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.PatternMatching.PApp @x1 @x2)
      FStar.Tactics.PatternMatching.pattern)
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.PatternMatching.pattern)
      (HasTypeFuel @u0 @x2 FStar.Tactics.PatternMatching.pattern)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.PatternMatching.PApp @x1 @x2)
       FStar.Tactics.PatternMatching.pattern))
    :qid data_elim_FStar.Tactics.PatternMatching.PApp))
  :named data_elim_FStar.Tactics.PatternMatching.PApp))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(167,2-167,5); use=FStar.Tactics.PatternMatching.fst(167,2-167,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.PatternMatching.PQn @x1)
      FStar.Tactics.PatternMatching.pattern)
     (HasTypeFuel @u0 @x1 (FStar.Tactics.PatternMatching.qn Dummy_value)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.PatternMatching.PQn @x1)
       FStar.Tactics.PatternMatching.pattern))
    :qid data_elim_FStar.Tactics.PatternMatching.PQn))
  :named data_elim_FStar.Tactics.PatternMatching.PQn))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(166,2-166,6); use=FStar.Tactics.PatternMatching.fst(166,2-166,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.PatternMatching.PVar @x1)
      FStar.Tactics.PatternMatching.pattern)
     (HasTypeFuel @u0 @x1 (FStar.Tactics.PatternMatching.varname Dummy_value)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.PatternMatching.PVar @x1)
       FStar.Tactics.PatternMatching.pattern))
    :qid data_elim_FStar.Tactics.PatternMatching.PVar))
  :named data_elim_FStar.Tactics.PatternMatching.PVar))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(196,2-196,16); use=FStar.Tactics.PatternMatching.fst(196,2-196,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.PatternMatching.SimpleMismatch @x1)
      FStar.Tactics.PatternMatching.match_exception)
     (HasTypeFuel
      @u0
      @x1
      (FStar.Pervasives.Native.tuple2
       U_zero
       U_zero
       FStar.Tactics.PatternMatching.pattern
       FStar.Tactics.NamedView.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.PatternMatching.SimpleMismatch @x1)
       FStar.Tactics.PatternMatching.match_exception))
    :qid data_elim_FStar.Tactics.PatternMatching.SimpleMismatch))
  :named data_elim_FStar.Tactics.PatternMatching.SimpleMismatch))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_res; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Success; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Failure; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(243,2-243,9); use=FStar.Tactics.PatternMatching.fst(243,2-243,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.PatternMatching.Success @u1 @x2 @x3)
      (FStar.Tactics.PatternMatching.match_res @u1 @x4))
     (and (HasTypeFuel @u0 @x4 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.PatternMatching.Success @u1 @x2 @x3)
       (FStar.Tactics.PatternMatching.match_res @u1 @x4)))
    :qid data_elim_FStar.Tactics.PatternMatching.Success))
  :named data_elim_FStar.Tactics.PatternMatching.Success))
; data constructor typing elim
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(198,2-198,26); use=FStar.Tactics.PatternMatching.fst(198,2-198,26)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.PatternMatching.UnsupportedTermInPattern @x1)
      FStar.Tactics.PatternMatching.match_exception)
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.PatternMatching.UnsupportedTermInPattern @x1)
       FStar.Tactics.PatternMatching.match_exception))
    :qid data_elim_FStar.Tactics.PatternMatching.UnsupportedTermInPattern))
  :named data_elim_FStar.Tactics.PatternMatching.UnsupportedTermInPattern))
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
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_res; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Success; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Failure; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(244,2-244,9); use=FStar.Tactics.PatternMatching.fst(244,2-244,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 FStar.Tactics.PatternMatching.match_exception))
     (HasTypeFuel
      @u0
      (FStar.Tactics.PatternMatching.Failure @u1 @x2 @x3)
      (FStar.Tactics.PatternMatching.match_res @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.PatternMatching.Failure @u1 @x2 @x3)
       (FStar.Tactics.PatternMatching.match_res @u1 @x2)))
    :qid data_typing_intro_FStar.Tactics.PatternMatching.Failure@tok))
  :named data_typing_intro_FStar.Tactics.PatternMatching.Failure@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(199,2-199,29); use=FStar.Tactics.PatternMatching.fst(199,2-199,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.typ)
     (HasTypeFuel
      @u0
      (FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder @x1)
      FStar.Tactics.PatternMatching.match_exception))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder @x1)
       FStar.Tactics.PatternMatching.match_exception))
    :qid data_typing_intro_FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder@tok))
  :named data_typing_intro_FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(195,2-195,14); use=FStar.Tactics.PatternMatching.fst(195,2-195,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (FStar.Pervasives.Native.tuple2
       U_zero
       U_zero
       (FStar.Tactics.PatternMatching.qn Dummy_value)
       (FStar.Tactics.PatternMatching.qn Dummy_value)))
     (HasTypeFuel
      @u0
      (FStar.Tactics.PatternMatching.NameMismatch @x1)
      FStar.Tactics.PatternMatching.match_exception))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.PatternMatching.NameMismatch @x1)
       FStar.Tactics.PatternMatching.match_exception))
    :qid data_typing_intro_FStar.Tactics.PatternMatching.NameMismatch@tok))
  :named data_typing_intro_FStar.Tactics.PatternMatching.NameMismatch@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(197,2-197,19); use=FStar.Tactics.PatternMatching.fst(197,2-197,19)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (FStar.Pervasives.Native.tuple3
       U_zero
       U_zero
       U_zero
       (FStar.Tactics.PatternMatching.varname Dummy_value)
       FStar.Tactics.NamedView.term
       FStar.Tactics.NamedView.term))
     (HasTypeFuel
      @u0
      (FStar.Tactics.PatternMatching.NonLinearMismatch @x1)
      FStar.Tactics.PatternMatching.match_exception))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.PatternMatching.NonLinearMismatch @x1)
       FStar.Tactics.PatternMatching.match_exception))
    :qid data_typing_intro_FStar.Tactics.PatternMatching.NonLinearMismatch@tok))
  :named data_typing_intro_FStar.Tactics.PatternMatching.NonLinearMismatch@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(169,2-169,6); use=FStar.Tactics.PatternMatching.fst(169,2-169,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.PatternMatching.pattern)
      (HasTypeFuel @u0 @x2 FStar.Tactics.PatternMatching.pattern))
     (HasTypeFuel
      @u0
      (FStar.Tactics.PatternMatching.PApp @x1 @x2)
      FStar.Tactics.PatternMatching.pattern))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.PatternMatching.PApp @x1 @x2)
       FStar.Tactics.PatternMatching.pattern))
    :qid data_typing_intro_FStar.Tactics.PatternMatching.PApp@tok))
  :named data_typing_intro_FStar.Tactics.PatternMatching.PApp@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(167,2-167,5); use=FStar.Tactics.PatternMatching.fst(167,2-167,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Tactics.PatternMatching.qn Dummy_value))
     (HasTypeFuel @u0 (FStar.Tactics.PatternMatching.PQn @x1) FStar.Tactics.PatternMatching.pattern))
    :pattern
     ((HasTypeFuel @u0 (FStar.Tactics.PatternMatching.PQn @x1) FStar.Tactics.PatternMatching.pattern))
    :qid data_typing_intro_FStar.Tactics.PatternMatching.PQn@tok))
  :named data_typing_intro_FStar.Tactics.PatternMatching.PQn@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(168,2-168,7); use=FStar.Tactics.PatternMatching.fst(168,2-168,7)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Tactics.PatternMatching.PType FStar.Tactics.PatternMatching.pattern)
    :pattern
     ((HasTypeFuel @u0 FStar.Tactics.PatternMatching.PType FStar.Tactics.PatternMatching.pattern))
    :qid data_typing_intro_FStar.Tactics.PatternMatching.PType@tok))
  :named data_typing_intro_FStar.Tactics.PatternMatching.PType@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(166,2-166,6); use=FStar.Tactics.PatternMatching.fst(166,2-166,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Tactics.PatternMatching.varname Dummy_value))
     (HasTypeFuel @u0 (FStar.Tactics.PatternMatching.PVar @x1) FStar.Tactics.PatternMatching.pattern))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.PatternMatching.PVar @x1)
       FStar.Tactics.PatternMatching.pattern))
    :qid data_typing_intro_FStar.Tactics.PatternMatching.PVar@tok))
  :named data_typing_intro_FStar.Tactics.PatternMatching.PVar@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(196,2-196,16); use=FStar.Tactics.PatternMatching.fst(196,2-196,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (FStar.Pervasives.Native.tuple2
       U_zero
       U_zero
       FStar.Tactics.PatternMatching.pattern
       FStar.Tactics.NamedView.term))
     (HasTypeFuel
      @u0
      (FStar.Tactics.PatternMatching.SimpleMismatch @x1)
      FStar.Tactics.PatternMatching.match_exception))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.PatternMatching.SimpleMismatch @x1)
       FStar.Tactics.PatternMatching.match_exception))
    :qid data_typing_intro_FStar.Tactics.PatternMatching.SimpleMismatch@tok))
  :named data_typing_intro_FStar.Tactics.PatternMatching.SimpleMismatch@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_res; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Success; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Failure; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(243,2-243,9); use=FStar.Tactics.PatternMatching.fst(243,2-243,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x2 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x2))
     (HasTypeFuel
      @u0
      (FStar.Tactics.PatternMatching.Success @u1 @x2 @x3)
      (FStar.Tactics.PatternMatching.match_res @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.PatternMatching.Success @u1 @x2 @x3)
       (FStar.Tactics.PatternMatching.match_res @u1 @x2)))
    :qid data_typing_intro_FStar.Tactics.PatternMatching.Success@tok))
  :named data_typing_intro_FStar.Tactics.PatternMatching.Success@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(198,2-198,26); use=FStar.Tactics.PatternMatching.fst(198,2-198,26)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
     (HasTypeFuel
      @u0
      (FStar.Tactics.PatternMatching.UnsupportedTermInPattern @x1)
      FStar.Tactics.PatternMatching.match_exception))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Tactics.PatternMatching.UnsupportedTermInPattern @x1)
       FStar.Tactics.PatternMatching.match_exception))
    :qid data_typing_intro_FStar.Tactics.PatternMatching.UnsupportedTermInPattern@tok))
  :named data_typing_intro_FStar.Tactics.PatternMatching.UnsupportedTermInPattern@tok))
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.PatternMatching.uu___is_Failure; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(244,2-244,9); use=FStar.Tactics.PatternMatching.fst(244,2-244,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.PatternMatching.uu___is_Failure @u0 @x1 @x2)
     (BoxBool (is-FStar.Tactics.PatternMatching.Failure @x2)))
    :pattern ((FStar.Tactics.PatternMatching.uu___is_Failure @u0 @x1 @x2))
    :qid disc_equation_FStar.Tactics.PatternMatching.Failure))
  :named disc_equation_FStar.Tactics.PatternMatching.Failure))
; Discriminator equation
;;; Fact-ids: Name FStar.Tactics.PatternMatching.uu___is_Success; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(243,2-243,9); use=FStar.Tactics.PatternMatching.fst(243,2-243,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.PatternMatching.uu___is_Success @u0 @x1 @x2)
     (BoxBool (is-FStar.Tactics.PatternMatching.Success @x2)))
    :pattern ((FStar.Tactics.PatternMatching.uu___is_Success @u0 @x1 @x2))
    :qid disc_equation_FStar.Tactics.PatternMatching.Success))
  :named disc_equation_FStar.Tactics.PatternMatching.Success))
; equality for proxy
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! (= FStar.Tactics.PatternMatching.PType@tok FStar.Tactics.PatternMatching.PType)
  :named equality_tok_FStar.Tactics.PatternMatching.PType@tok))
; Equation for FStar.Stubs.Reflection.Types.typ
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.typ; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= FStar.Stubs.Reflection.Types.typ FStar.Stubs.Reflection.Types.term)
  :named equation_FStar.Stubs.Reflection.Types.typ))
; Equation for FStar.Tactics.NamedView.term
;;; Fact-ids: Name FStar.Tactics.NamedView.term; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.term FStar.Stubs.Reflection.Types.term)
  :named equation_FStar.Tactics.NamedView.term))
; Equation for FStar.Tactics.PatternMatching.qn
;;; Fact-ids: Name FStar.Tactics.PatternMatching.qn; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(163,5-163,7); use=FStar.Tactics.PatternMatching.fst(163,5-163,7)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.Tactics.PatternMatching.fst(163,5-163,7); use=FStar.Tactics.PatternMatching.fst(163,5-163,7)
     (FStar.Tactics.PatternMatching.qn @u0)
     Prims.string)
    :pattern
     (;; def=FStar.Tactics.PatternMatching.fst(163,5-163,7); use=FStar.Tactics.PatternMatching.fst(163,5-163,7)
      (FStar.Tactics.PatternMatching.qn @u0))
    :qid equation_FStar.Tactics.PatternMatching.qn))
  :named equation_FStar.Tactics.PatternMatching.qn))
; Equation for FStar.Tactics.PatternMatching.varname
;;; Fact-ids: Name FStar.Tactics.PatternMatching.varname; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(161,5-161,12); use=FStar.Tactics.PatternMatching.fst(161,5-161,12)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.Tactics.PatternMatching.fst(161,5-161,12); use=FStar.Tactics.PatternMatching.fst(161,5-161,12)
     (FStar.Tactics.PatternMatching.varname @u0)
     Prims.string)
    :pattern
     (;; def=FStar.Tactics.PatternMatching.fst(161,5-161,12); use=FStar.Tactics.PatternMatching.fst(161,5-161,12)
      (FStar.Tactics.PatternMatching.varname @u0))
    :qid equation_FStar.Tactics.PatternMatching.varname))
  :named equation_FStar.Tactics.PatternMatching.varname))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (= 147 (Term_constr_id (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2)))
    :pattern ((FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
    :qid fresh_token_FStar.Pervasives.Native.tuple3@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple3@tok))
; fresh token
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_res; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Success; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Failure; Namespace FStar.Tactics.PatternMatching
(assert
 (! (forall ((@u0 Universe))
   (! (= 297 (Term_constr_id (FStar.Tactics.PatternMatching.match_res@tok @u0)))
    :pattern ((FStar.Tactics.PatternMatching.match_res@tok @u0))
    :qid fresh_token_FStar.Tactics.PatternMatching.match_res@tok))
  :named fresh_token_FStar.Tactics.PatternMatching.match_res@tok))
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
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(194,10-194,25); use=FStar.Tactics.PatternMatching.fst(194,10-194,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Tactics.PatternMatching.match_exception)
     (or
      (is-FStar.Tactics.PatternMatching.NameMismatch @x1)
      (is-FStar.Tactics.PatternMatching.SimpleMismatch @x1)
      (is-FStar.Tactics.PatternMatching.NonLinearMismatch @x1)
      (is-FStar.Tactics.PatternMatching.UnsupportedTermInPattern @x1)
      (is-FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Tactics.PatternMatching.match_exception))
    :qid fuel_guarded_inversion_FStar.Tactics.PatternMatching.match_exception))
  :named fuel_guarded_inversion_FStar.Tactics.PatternMatching.match_exception))
; inversion axiom
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_res; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Success; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Failure; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(242,10-242,19); use=FStar.Tactics.PatternMatching.fst(242,10-242,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.Tactics.PatternMatching.match_res @u2 @x3))
     (or
      (and
       (is-FStar.Tactics.PatternMatching.Success @x1)
       (= @u2 (FStar.Tactics.PatternMatching.Success_@0 @x1))
       (= @x3 (FStar.Tactics.PatternMatching.Success_@a @x1)))
      (and
       (is-FStar.Tactics.PatternMatching.Failure @x1)
       (= @u2 (FStar.Tactics.PatternMatching.Failure_@0 @x1))
       (= @x3 (FStar.Tactics.PatternMatching.Failure_@a @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.Tactics.PatternMatching.match_res @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Tactics.PatternMatching.match_res))
  :named fuel_guarded_inversion_FStar.Tactics.PatternMatching.match_res))
; inversion axiom
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(165,5-165,12); use=FStar.Tactics.PatternMatching.fst(165,5-165,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Tactics.PatternMatching.pattern)
     (or
      (is-FStar.Tactics.PatternMatching.PVar @x1)
      (is-FStar.Tactics.PatternMatching.PQn @x1)
      (is-FStar.Tactics.PatternMatching.PType @x1)
      (is-FStar.Tactics.PatternMatching.PApp @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Tactics.PatternMatching.pattern))
    :qid fuel_guarded_inversion_FStar.Tactics.PatternMatching.pattern))
  :named fuel_guarded_inversion_FStar.Tactics.PatternMatching.pattern))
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
;;; Fact-ids: Name FStar.Tactics.NamedView.term; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.term (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.term))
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
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! (HasType FStar.Tactics.PatternMatching.match_exception (Tm_type U_zero))
  :named kinding_FStar.Tactics.PatternMatching.match_exception@tok))
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_res; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Success; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Failure; Namespace FStar.Tactics.PatternMatching
(assert
 (! (and
   ;; def=FStar.Tactics.PatternMatching.fst(242,10-242,19); use=FStar.Tactics.PatternMatching.fst(242,10-242,19)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Tactics.PatternMatching.match_res@tok @u0))
     :pattern ((FStar.Tactics.PatternMatching.match_res@tok @u0))
     :qid kinding_FStar.Tactics.PatternMatching.match_res@tok))
   ;; def=FStar.Tactics.PatternMatching.fst(242,10-242,19); use=FStar.Tactics.PatternMatching.fst(242,10-242,19)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Tactics.PatternMatching.match_res @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Tactics.PatternMatching.match_res @u0 @x1))
     :qid kinding_FStar.Tactics.PatternMatching.match_res@tok.1)))
  :named kinding_FStar.Tactics.PatternMatching.match_res@tok))
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! (HasType FStar.Tactics.PatternMatching.pattern (Tm_type U_zero))
  :named kinding_FStar.Tactics.PatternMatching.pattern@tok))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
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
;;; Fact-ids: Name FStar.Tactics.V2.Derived.op_Less_Bar_Greater; Namespace FStar.Tactics.V2.Derived
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(474,13-476,27); use=FStar.Tactics.V2.Derived.fst(474,25-477,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(474,13-476,27); use=FStar.Tactics.V2.Derived.fst(474,25-477,8)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d))
  :named non_total_function_typing_Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d))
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
;;; Fact-ids: Name FStar.Tactics.MApply.termable; Namespace FStar.Tactics.MApply; Name FStar.Tactics.MApply.Mktermable; Namespace FStar.Tactics.MApply
(assert
 (! ;; def=FStar.Tactics.MApply.fsti(10,16-11,25); use=FStar.Tactics.MApply.fsti(11,12-11,25)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.MApply.fsti(10,16-11,25); use=FStar.Tactics.MApply.fsti(11,12-11,25)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708))
  :named non_total_function_typing_Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.V2.Derived.discard; Namespace FStar.Tactics.V2.Derived
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(513,19-513,33); use=FStar.Tactics.V2.Derived.fst(513,19-513,33)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(513,19-513,33); use=FStar.Tactics.V2.Derived.fst(513,19-513,33)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d))
  :named non_total_function_typing_Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d))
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
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_res; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Success; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Failure; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(244,2-244,9); use=FStar.Tactics.PatternMatching.fst(244,2-244,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.PatternMatching.Failure_@0 (FStar.Tactics.PatternMatching.Failure @u0 @x1 @x2))
     @u0)
    :pattern ((FStar.Tactics.PatternMatching.Failure @u0 @x1 @x2))
    :qid projection_inverse_FStar.Tactics.PatternMatching.Failure_@0))
  :named projection_inverse_FStar.Tactics.PatternMatching.Failure_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_res; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Success; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Failure; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(244,2-244,9); use=FStar.Tactics.PatternMatching.fst(244,2-244,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.PatternMatching.Failure_@_0 (FStar.Tactics.PatternMatching.Failure @u0 @x1 @x2))
     @x2)
    :pattern ((FStar.Tactics.PatternMatching.Failure @u0 @x1 @x2))
    :qid projection_inverse_FStar.Tactics.PatternMatching.Failure_@_0))
  :named projection_inverse_FStar.Tactics.PatternMatching.Failure_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_res; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Success; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Failure; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(244,2-244,9); use=FStar.Tactics.PatternMatching.fst(244,2-244,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.PatternMatching.Failure_@a (FStar.Tactics.PatternMatching.Failure @u0 @x1 @x2))
     @x1)
    :pattern ((FStar.Tactics.PatternMatching.Failure @u0 @x1 @x2))
    :qid projection_inverse_FStar.Tactics.PatternMatching.Failure_@a))
  :named projection_inverse_FStar.Tactics.PatternMatching.Failure_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(199,2-199,29); use=FStar.Tactics.PatternMatching.fst(199,2-199,29)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder_@_0
      (FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder @x0))
     @x0)
    :pattern ((FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder @x0))
    :qid projection_inverse_FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder_@_0))
  :named projection_inverse_FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(195,2-195,14); use=FStar.Tactics.PatternMatching.fst(195,2-195,14)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.PatternMatching.NameMismatch_@_0
      (FStar.Tactics.PatternMatching.NameMismatch @x0))
     @x0)
    :pattern ((FStar.Tactics.PatternMatching.NameMismatch @x0))
    :qid projection_inverse_FStar.Tactics.PatternMatching.NameMismatch_@_0))
  :named projection_inverse_FStar.Tactics.PatternMatching.NameMismatch_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(197,2-197,19); use=FStar.Tactics.PatternMatching.fst(197,2-197,19)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.PatternMatching.NonLinearMismatch_@_0
      (FStar.Tactics.PatternMatching.NonLinearMismatch @x0))
     @x0)
    :pattern ((FStar.Tactics.PatternMatching.NonLinearMismatch @x0))
    :qid projection_inverse_FStar.Tactics.PatternMatching.NonLinearMismatch_@_0))
  :named projection_inverse_FStar.Tactics.PatternMatching.NonLinearMismatch_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(169,2-169,6); use=FStar.Tactics.PatternMatching.fst(169,2-169,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Tactics.PatternMatching.PApp_@arg (FStar.Tactics.PatternMatching.PApp @x0 @x1)) @x1)
    :pattern ((FStar.Tactics.PatternMatching.PApp @x0 @x1))
    :qid projection_inverse_FStar.Tactics.PatternMatching.PApp_@arg))
  :named projection_inverse_FStar.Tactics.PatternMatching.PApp_@arg))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(169,2-169,6); use=FStar.Tactics.PatternMatching.fst(169,2-169,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Tactics.PatternMatching.PApp_@hd (FStar.Tactics.PatternMatching.PApp @x0 @x1)) @x0)
    :pattern ((FStar.Tactics.PatternMatching.PApp @x0 @x1))
    :qid projection_inverse_FStar.Tactics.PatternMatching.PApp_@hd))
  :named projection_inverse_FStar.Tactics.PatternMatching.PApp_@hd))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(167,2-167,5); use=FStar.Tactics.PatternMatching.fst(167,2-167,5)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.PatternMatching.PQn_@qn (FStar.Tactics.PatternMatching.PQn @x0)) @x0)
    :pattern ((FStar.Tactics.PatternMatching.PQn @x0))
    :qid projection_inverse_FStar.Tactics.PatternMatching.PQn_@qn))
  :named projection_inverse_FStar.Tactics.PatternMatching.PQn_@qn))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(166,2-166,6); use=FStar.Tactics.PatternMatching.fst(166,2-166,6)
  (forall ((@x0 Term))
   (! (= (FStar.Tactics.PatternMatching.PVar_@name (FStar.Tactics.PatternMatching.PVar @x0)) @x0)
    :pattern ((FStar.Tactics.PatternMatching.PVar @x0))
    :qid projection_inverse_FStar.Tactics.PatternMatching.PVar_@name))
  :named projection_inverse_FStar.Tactics.PatternMatching.PVar_@name))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(196,2-196,16); use=FStar.Tactics.PatternMatching.fst(196,2-196,16)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.PatternMatching.SimpleMismatch_@_0
      (FStar.Tactics.PatternMatching.SimpleMismatch @x0))
     @x0)
    :pattern ((FStar.Tactics.PatternMatching.SimpleMismatch @x0))
    :qid projection_inverse_FStar.Tactics.PatternMatching.SimpleMismatch_@_0))
  :named projection_inverse_FStar.Tactics.PatternMatching.SimpleMismatch_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_res; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Success; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Failure; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(243,2-243,9); use=FStar.Tactics.PatternMatching.fst(243,2-243,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.PatternMatching.Success_@0 (FStar.Tactics.PatternMatching.Success @u0 @x1 @x2))
     @u0)
    :pattern ((FStar.Tactics.PatternMatching.Success @u0 @x1 @x2))
    :qid projection_inverse_FStar.Tactics.PatternMatching.Success_@0))
  :named projection_inverse_FStar.Tactics.PatternMatching.Success_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_res; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Success; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Failure; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(243,2-243,9); use=FStar.Tactics.PatternMatching.fst(243,2-243,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.PatternMatching.Success_@_0 (FStar.Tactics.PatternMatching.Success @u0 @x1 @x2))
     @x2)
    :pattern ((FStar.Tactics.PatternMatching.Success @u0 @x1 @x2))
    :qid projection_inverse_FStar.Tactics.PatternMatching.Success_@_0))
  :named projection_inverse_FStar.Tactics.PatternMatching.Success_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_res; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Success; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Failure; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(243,2-243,9); use=FStar.Tactics.PatternMatching.fst(243,2-243,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.PatternMatching.Success_@a (FStar.Tactics.PatternMatching.Success @u0 @x1 @x2))
     @x1)
    :pattern ((FStar.Tactics.PatternMatching.Success @u0 @x1 @x2))
    :qid projection_inverse_FStar.Tactics.PatternMatching.Success_@a))
  :named projection_inverse_FStar.Tactics.PatternMatching.Success_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(198,2-198,26); use=FStar.Tactics.PatternMatching.fst(198,2-198,26)
  (forall ((@x0 Term))
   (! (=
     (FStar.Tactics.PatternMatching.UnsupportedTermInPattern_@_0
      (FStar.Tactics.PatternMatching.UnsupportedTermInPattern @x0))
     @x0)
    :pattern ((FStar.Tactics.PatternMatching.UnsupportedTermInPattern @x0))
    :qid projection_inverse_FStar.Tactics.PatternMatching.UnsupportedTermInPattern_@_0))
  :named projection_inverse_FStar.Tactics.PatternMatching.UnsupportedTermInPattern_@_0))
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
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_res; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Success; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Failure; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(244,2-244,9); use=FStar.Tactics.PatternMatching.fst(244,2-244,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.PatternMatching.Failure @u1 @x2 @x3)
      (FStar.Tactics.PatternMatching.match_res @u1 @x4))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x3
       (FStar.Tactics.PatternMatching.Failure @u1 @x2 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.PatternMatching.Failure @u1 @x2 @x3)
       (FStar.Tactics.PatternMatching.match_res @u1 @x4)))
    :qid subterm_ordering_FStar.Tactics.PatternMatching.Failure))
  :named subterm_ordering_FStar.Tactics.PatternMatching.Failure))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(199,2-199,29); use=FStar.Tactics.PatternMatching.fst(199,2-199,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder @x1)
      FStar.Tactics.PatternMatching.match_exception)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder @x1)
       FStar.Tactics.PatternMatching.match_exception))
    :qid subterm_ordering_FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder))
  :named subterm_ordering_FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(195,2-195,14); use=FStar.Tactics.PatternMatching.fst(195,2-195,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.PatternMatching.NameMismatch @x1)
      FStar.Tactics.PatternMatching.match_exception)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.PatternMatching.NameMismatch @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.PatternMatching.NameMismatch @x1)
       FStar.Tactics.PatternMatching.match_exception))
    :qid subterm_ordering_FStar.Tactics.PatternMatching.NameMismatch))
  :named subterm_ordering_FStar.Tactics.PatternMatching.NameMismatch))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(197,2-197,19); use=FStar.Tactics.PatternMatching.fst(197,2-197,19)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.PatternMatching.NonLinearMismatch @x1)
      FStar.Tactics.PatternMatching.match_exception)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.PatternMatching.NonLinearMismatch @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.PatternMatching.NonLinearMismatch @x1)
       FStar.Tactics.PatternMatching.match_exception))
    :qid subterm_ordering_FStar.Tactics.PatternMatching.NonLinearMismatch))
  :named subterm_ordering_FStar.Tactics.PatternMatching.NonLinearMismatch))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(169,2-169,6); use=FStar.Tactics.PatternMatching.fst(169,2-169,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.PatternMatching.PApp @x1 @x2)
      FStar.Tactics.PatternMatching.pattern)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Tactics.PatternMatching.PApp @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Tactics.PatternMatching.PApp @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.PatternMatching.PApp @x1 @x2)
       FStar.Tactics.PatternMatching.pattern))
    :qid subterm_ordering_FStar.Tactics.PatternMatching.PApp))
  :named subterm_ordering_FStar.Tactics.PatternMatching.PApp))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(167,2-167,5); use=FStar.Tactics.PatternMatching.fst(167,2-167,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.PatternMatching.PQn @x1)
      FStar.Tactics.PatternMatching.pattern)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.PatternMatching.PQn @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.PatternMatching.PQn @x1)
       FStar.Tactics.PatternMatching.pattern))
    :qid subterm_ordering_FStar.Tactics.PatternMatching.PQn))
  :named subterm_ordering_FStar.Tactics.PatternMatching.PQn))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(166,2-166,6); use=FStar.Tactics.PatternMatching.fst(166,2-166,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.PatternMatching.PVar @x1)
      FStar.Tactics.PatternMatching.pattern)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.PatternMatching.PVar @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.PatternMatching.PVar @x1)
       FStar.Tactics.PatternMatching.pattern))
    :qid subterm_ordering_FStar.Tactics.PatternMatching.PVar))
  :named subterm_ordering_FStar.Tactics.PatternMatching.PVar))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(196,2-196,16); use=FStar.Tactics.PatternMatching.fst(196,2-196,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.PatternMatching.SimpleMismatch @x1)
      FStar.Tactics.PatternMatching.match_exception)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.PatternMatching.SimpleMismatch @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.PatternMatching.SimpleMismatch @x1)
       FStar.Tactics.PatternMatching.match_exception))
    :qid subterm_ordering_FStar.Tactics.PatternMatching.SimpleMismatch))
  :named subterm_ordering_FStar.Tactics.PatternMatching.SimpleMismatch))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_res; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Success; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Failure; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(243,2-243,9); use=FStar.Tactics.PatternMatching.fst(243,2-243,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.PatternMatching.Success @u1 @x2 @x3)
      (FStar.Tactics.PatternMatching.match_res @u1 @x4))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x3
       (FStar.Tactics.PatternMatching.Success @u1 @x2 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.PatternMatching.Success @u1 @x2 @x3)
       (FStar.Tactics.PatternMatching.match_res @u1 @x4)))
    :qid subterm_ordering_FStar.Tactics.PatternMatching.Success))
  :named subterm_ordering_FStar.Tactics.PatternMatching.Success))
; subterm ordering
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_exception; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NameMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.SimpleMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.NonLinearMismatch; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.UnsupportedTermInPattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.IncorrectTypeInAbsPatBinder; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(198,2-198,26); use=FStar.Tactics.PatternMatching.fst(198,2-198,26)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Tactics.PatternMatching.UnsupportedTermInPattern @x1)
      FStar.Tactics.PatternMatching.match_exception)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Tactics.PatternMatching.UnsupportedTermInPattern @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Tactics.PatternMatching.UnsupportedTermInPattern @x1)
       FStar.Tactics.PatternMatching.match_exception))
    :qid subterm_ordering_FStar.Tactics.PatternMatching.UnsupportedTermInPattern))
  :named subterm_ordering_FStar.Tactics.PatternMatching.UnsupportedTermInPattern))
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
;;; Fact-ids: Name FStar.Tactics.PatternMatching.match_res; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Success; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.Failure; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(242,10-242,19); use=FStar.Tactics.PatternMatching.fst(242,10-242,19)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (ApplyTT (FStar.Tactics.PatternMatching.match_res@tok @u0) @x1)
     (FStar.Tactics.PatternMatching.match_res @u0 @x1))
    :pattern ((ApplyTT (FStar.Tactics.PatternMatching.match_res@tok @u0) @x1))
    :pattern ((FStar.Tactics.PatternMatching.match_res @u0 @x1))
    :qid token_correspondence_FStar.Tactics.PatternMatching.match_res@tok))
  :named token_correspondence_FStar.Tactics.PatternMatching.match_res@tok))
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
;;; Fact-ids: Name FStar.Tactics.NamedView.term; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.term (Tm_type U_zero))
  :named typing_FStar.Tactics.NamedView.term))
; free var typing
;;; Fact-ids: Name FStar.Tactics.PatternMatching.qn; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(163,5-163,7); use=FStar.Tactics.PatternMatching.fst(163,5-163,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Tactics.PatternMatching.qn @u0) Prims.eqtype)
    :pattern ((FStar.Tactics.PatternMatching.qn @u0))
    :qid typing_FStar.Tactics.PatternMatching.qn))
  :named typing_FStar.Tactics.PatternMatching.qn))
; free var typing
;;; Fact-ids: Name FStar.Tactics.PatternMatching.uu___is_Failure; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(244,2-244,9); use=FStar.Tactics.PatternMatching.fst(244,2-244,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Tactics.PatternMatching.match_res @u0 @x1)))
     (HasType (FStar.Tactics.PatternMatching.uu___is_Failure @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Tactics.PatternMatching.uu___is_Failure @u0 @x1 @x2))
    :qid typing_FStar.Tactics.PatternMatching.uu___is_Failure))
  :named typing_FStar.Tactics.PatternMatching.uu___is_Failure))
; free var typing
;;; Fact-ids: Name FStar.Tactics.PatternMatching.uu___is_Success; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(243,2-243,9); use=FStar.Tactics.PatternMatching.fst(243,2-243,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Tactics.PatternMatching.match_res @u0 @x1)))
     (HasType (FStar.Tactics.PatternMatching.uu___is_Success @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Tactics.PatternMatching.uu___is_Success @u0 @x1 @x2))
    :qid typing_FStar.Tactics.PatternMatching.uu___is_Success))
  :named typing_FStar.Tactics.PatternMatching.uu___is_Success))
; free var typing
;;; Fact-ids: Name FStar.Tactics.PatternMatching.varname; Namespace FStar.Tactics.PatternMatching
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(161,5-161,12); use=FStar.Tactics.PatternMatching.fst(161,5-161,12)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Tactics.PatternMatching.varname @u0) Prims.eqtype)
    :pattern ((FStar.Tactics.PatternMatching.varname @u0))
    :qid typing_FStar.Tactics.PatternMatching.varname))
  :named typing_FStar.Tactics.PatternMatching.varname))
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
;;; Fact-ids: Name FStar.Tactics.PatternMatching.pattern; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PVar; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PQn; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PType; Namespace FStar.Tactics.PatternMatching; Name FStar.Tactics.PatternMatching.PApp; Namespace FStar.Tactics.PatternMatching
(assert
 (! (HasType FStar.Tactics.PatternMatching.PType@tok FStar.Tactics.PatternMatching.pattern)
  :named typing_tok_FStar.Tactics.PatternMatching.PType@tok))
(push) ;; push{1
; universe local constant
(declare-fun uu___133 () Universe)
; universe local constant
(declare-fun uu___134 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: a -> match_res b
(declare-fun Tm_arrow_5927eb1bbb960fed2464fc3f2276c167 (Term Universe Term Universe) Term)
; kinding_Tm_arrow_5927eb1bbb960fed2464fc3f2276c167
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(265,18-265,43); use=FStar.Tactics.PatternMatching.fst(265,27-265,43)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_5927eb1bbb960fed2464fc3f2276c167 @x0 @u1 @x2 @u3) (Tm_type (U_max @u3 @u1)))
    :pattern
     ((HasType (Tm_arrow_5927eb1bbb960fed2464fc3f2276c167 @x0 @u1 @x2 @u3) (Tm_type (U_max @u3 @u1))))
    :qid kinding_Tm_arrow_5927eb1bbb960fed2464fc3f2276c167))
  :named kinding_Tm_arrow_5927eb1bbb960fed2464fc3f2276c167))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(265,18-265,43); use=FStar.Tactics.PatternMatching.fst(265,27-265,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_5927eb1bbb960fed2464fc3f2276c167 @x2 @u3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_5927eb1bbb960fed2464fc3f2276c167 @x2 @u3 @x4 @u5)))
    :qid FStar.Tactics.PatternMatching_pre_typing_Tm_arrow_5927eb1bbb960fed2464fc3f2276c167))
  :named FStar.Tactics.PatternMatching_pre_typing_Tm_arrow_5927eb1bbb960fed2464fc3f2276c167))
; interpretation_Tm_arrow_5927eb1bbb960fed2464fc3f2276c167
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(265,18-265,43); use=FStar.Tactics.PatternMatching.fst(265,27-265,43)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5927eb1bbb960fed2464fc3f2276c167 @x1 @u2 @x3 @u4))
     (and
      ;; def=FStar.Tactics.PatternMatching.fst(265,18-265,43); use=FStar.Tactics.PatternMatching.fst(265,27-265,43)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (FStar.Tactics.PatternMatching.match_res @u2 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.Tactics.PatternMatching_interpretation_Tm_arrow_5927eb1bbb960fed2464fc3f2276c167.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5927eb1bbb960fed2464fc3f2276c167 @x1 @u2 @x3 @u4)))
    :qid FStar.Tactics.PatternMatching_interpretation_Tm_arrow_5927eb1bbb960fed2464fc3f2276c167))
  :named FStar.Tactics.PatternMatching_interpretation_Tm_arrow_5927eb1bbb960fed2464fc3f2276c167))


; Encoding query formula : forall (a: Type) (b: Type) (f: (_: a -> FStar.Tactics.PatternMatching.match_res b)) (aa: a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: b -> Prims.prop)).
;     (forall (r: b). p r) ==>
;     (forall (k: (_: b -> Prims.prop)).
;         (forall (r: b). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Success? (f aa)) /\ ~(Failure? (f aa)) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lift_exn_tac’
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
       (HasType @x0 (Tm_type uu___133))
       (HasType @x1 (Tm_type uu___134))
       (HasType @x2 (Tm_arrow_5927eb1bbb960fed2464fc3f2276c167 @x0 uu___134 @x1 uu___133))
       (HasType @x3 @x0))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 uu___134))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.PatternMatching.fst(266,2-268,61)
          (forall ((@x5 Term))
           (! (implies
             (or label_1 (HasType @x5 @x1))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.PatternMatching.fst(266,2-268,61)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.PatternMatching.fst(266,2-268,61)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.PatternMatching.fst(266,2-268,61)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.PatternMatching.fst(266,2-268,61)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 uu___134))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.PatternMatching.fst(266,2-268,61)
             (forall ((@x6 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.PatternMatching.fst(266,2-268,61)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.PatternMatching.fst(266,2-268,61)
                (ApplyTT @x5 @x6))
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.4))
             ;; def=FStar.Tactics.PatternMatching.fst(266,8-266,12); use=FStar.Tactics.PatternMatching.fst(266,8-266,12)
             (not
              ;; def=FStar.Tactics.PatternMatching.fst(266,8-266,12); use=FStar.Tactics.PatternMatching.fst(266,8-266,12)
              (BoxBool_proj_0
               (FStar.Tactics.PatternMatching.uu___is_Success uu___134 @x1 (ApplyTT @x2 @x3))))
             ;; def=FStar.Tactics.PatternMatching.fst(266,8-266,12); use=FStar.Tactics.PatternMatching.fst(266,8-266,12)
             (not
              ;; def=FStar.Tactics.PatternMatching.fst(266,8-266,12); use=FStar.Tactics.PatternMatching.fst(266,8-266,12)
              (BoxBool_proj_0
               (FStar.Tactics.PatternMatching.uu___is_Failure uu___134 @x1 (ApplyTT @x2 @x3)))))
            label_2)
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

; QUERY ID: (FStar.Tactics.PatternMatching.lift_exn_tac, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___133 () Universe)
; universe local constant
(declare-fun uu___134 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: a -> match_res b
(declare-fun Tm_arrow_5927eb1bbb960fed2464fc3f2276c167 (Term Universe Term Universe) Term)
; kinding_Tm_arrow_5927eb1bbb960fed2464fc3f2276c167
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(270,21-270,46); use=FStar.Tactics.PatternMatching.fst(270,30-270,46)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_5927eb1bbb960fed2464fc3f2276c167 @x0 @u1 @x2 @u3) (Tm_type (U_max @u3 @u1)))
    :pattern
     ((HasType (Tm_arrow_5927eb1bbb960fed2464fc3f2276c167 @x0 @u1 @x2 @u3) (Tm_type (U_max @u3 @u1))))
    :qid kinding_Tm_arrow_5927eb1bbb960fed2464fc3f2276c167))
  :named kinding_Tm_arrow_5927eb1bbb960fed2464fc3f2276c167))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(270,21-270,46); use=FStar.Tactics.PatternMatching.fst(270,30-270,46)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_5927eb1bbb960fed2464fc3f2276c167 @x2 @u3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_5927eb1bbb960fed2464fc3f2276c167 @x2 @u3 @x4 @u5)))
    :qid FStar.Tactics.PatternMatching_pre_typing_Tm_arrow_5927eb1bbb960fed2464fc3f2276c167))
  :named FStar.Tactics.PatternMatching_pre_typing_Tm_arrow_5927eb1bbb960fed2464fc3f2276c167))
; interpretation_Tm_arrow_5927eb1bbb960fed2464fc3f2276c167
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.PatternMatching.fst(270,21-270,46); use=FStar.Tactics.PatternMatching.fst(270,30-270,46)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5927eb1bbb960fed2464fc3f2276c167 @x1 @u2 @x3 @u4))
     (and
      ;; def=FStar.Tactics.PatternMatching.fst(270,21-270,46); use=FStar.Tactics.PatternMatching.fst(270,30-270,46)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (FStar.Tactics.PatternMatching.match_res @u2 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.Tactics.PatternMatching_interpretation_Tm_arrow_5927eb1bbb960fed2464fc3f2276c167.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5927eb1bbb960fed2464fc3f2276c167 @x1 @u2 @x3 @u4)))
    :qid FStar.Tactics.PatternMatching_interpretation_Tm_arrow_5927eb1bbb960fed2464fc3f2276c167))
  :named FStar.Tactics.PatternMatching_interpretation_Tm_arrow_5927eb1bbb960fed2464fc3f2276c167))


; Encoding query formula : forall (a: Type) (b: Type) (f: (_: a -> FStar.Tactics.PatternMatching.match_res b)) (aa: a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: b -> Prims.prop)).
;     (forall (r: b). p r) ==>
;     (forall (k: (_: b -> Prims.prop)).
;         (forall (r: b). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Success? (f aa)) /\ ~(Failure? (f aa)) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lift_exn_tactic’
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
       (HasType @x0 (Tm_type uu___133))
       (HasType @x1 (Tm_type uu___134))
       (HasType @x2 (Tm_arrow_5927eb1bbb960fed2464fc3f2276c167 @x0 uu___134 @x1 uu___133))
       (HasType @x3 @x0))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 uu___134))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.PatternMatching.fst(271,2-273,61)
          (forall ((@x5 Term))
           (! (implies
             (or label_1 (HasType @x5 @x1))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.PatternMatching.fst(271,2-273,61)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.PatternMatching.fst(271,2-273,61)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.PatternMatching.fst(271,2-273,61)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.PatternMatching.fst(271,2-273,61)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 uu___134))
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.PatternMatching.fst(271,2-273,61)
             (forall ((@x6 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.PatternMatching.fst(271,2-273,61)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.PatternMatching.fst(271,2-273,61)
                (ApplyTT @x5 @x6))
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.4))
             ;; def=FStar.Tactics.PatternMatching.fst(271,8-271,12); use=FStar.Tactics.PatternMatching.fst(271,8-271,12)
             (not
              ;; def=FStar.Tactics.PatternMatching.fst(271,8-271,12); use=FStar.Tactics.PatternMatching.fst(271,8-271,12)
              (BoxBool_proj_0
               (FStar.Tactics.PatternMatching.uu___is_Success uu___134 @x1 (ApplyTT @x2 @x3))))
             ;; def=FStar.Tactics.PatternMatching.fst(271,8-271,12); use=FStar.Tactics.PatternMatching.fst(271,8-271,12)
             (not
              ;; def=FStar.Tactics.PatternMatching.fst(271,8-271,12); use=FStar.Tactics.PatternMatching.fst(271,8-271,12)
              (BoxBool_proj_0
               (FStar.Tactics.PatternMatching.uu___is_Failure uu___134 @x1 (ApplyTT @x2 @x3)))))
            label_2)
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

; QUERY ID: (FStar.Tactics.PatternMatching.lift_exn_tactic, 1)
; STATUS: unsat
