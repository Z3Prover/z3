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
(declare-fun Non_total_Tm_arrow_50101622d41f1f80202e8354c35996b7 (Term) Term)
(declare-fun Prims.prop () Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.NotAListLiteral ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 102) (= __@x0 FStar.Stubs.Tactics.Common.NotAListLiteral)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.SKIP ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 117) (= __@x0 FStar.Stubs.Tactics.Common.SKIP)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.Stop ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 121) (= __@x0 FStar.Stubs.Tactics.Common.Stop)))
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
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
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
;;; Fact-ids: Name FStar.Tactics.Effect.tac_repr; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(36,14-37,16); use=FStar.Tactics.Effect.fsti(37,2-37,24)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.Effect.fsti(36,14-37,16); use=FStar.Tactics.Effect.fsti(37,2-37,24)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_50101622d41f1f80202e8354c35996b7 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_50101622d41f1f80202e8354c35996b7 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_50101622d41f1f80202e8354c35996b7.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_50101622d41f1f80202e8354c35996b7))
  :named non_total_function_typing_Non_total_Tm_arrow_50101622d41f1f80202e8354c35996b7))
; free var typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
(push) ;; push{1
; universe local constant
(declare-fun uu___28 () Universe)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type) (x: a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: a -> Prims.prop)) (q: (_: a -> Prims.prop)).
;     (forall (x: a). p x ==> q x) ==> p x ==> q x
; Context: While encoding a query
; While typechecking the top-level declaration ‘let tac_return_wp’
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
      (and (HasType @x0 (Tm_type uu___28)) (HasType @x1 @x0))
      ;; def=FStar.Tactics.Effect.fsti(31,2-32,47); use=FStar.Tactics.Effect.fsti(41,2-41,20)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___28))
          (HasType @x3 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___28))
          ;; def=FStar.Tactics.Effect.fsti(32,4-32,27); use=FStar.Tactics.Effect.fsti(41,2-41,20)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 @x0)
              ;; def=FStar.Tactics.Effect.fsti(32,15-32,18); use=FStar.Tactics.Effect.fsti(41,2-41,20)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(32,15-32,18); use=FStar.Tactics.Effect.fsti(41,2-41,20)
               (ApplyTT @x2 @x4)))
             ;; def=FStar.Tactics.Effect.fsti(32,23-32,26); use=FStar.Tactics.Effect.fsti(41,2-41,20)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(32,23-32,26); use=FStar.Tactics.Effect.fsti(41,2-41,20)
              (ApplyTT @x3 @x4)))
            :qid @query.2))
          ;; def=FStar.Tactics.Effect.fsti(41,14-41,20); use=FStar.Tactics.Effect.fsti(41,14-41,20)
          (Valid
           ;; def=FStar.Tactics.Effect.fsti(41,14-41,20); use=FStar.Tactics.Effect.fsti(41,14-41,20)
           (ApplyTT @x2 @x1)))
         ;; def=FStar.Tactics.Effect.fsti(41,14-41,20); use=FStar.Tactics.Effect.fsti(41,14-41,20)
         (or
          label_1
          ;; def=FStar.Tactics.Effect.fsti(41,14-41,20); use=FStar.Tactics.Effect.fsti(41,14-41,20)
          (Valid
           ;; def=FStar.Tactics.Effect.fsti(41,14-41,20); use=FStar.Tactics.Effect.fsti(41,14-41,20)
           (ApplyTT @x3 @x1))))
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

; QUERY ID: (FStar.Tactics.Effect.tac_return_wp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.Effect.tac_wp_t (Universe Term) Term)
(declare-fun FStar.Tactics.Effect.tac_wp_t0 (Universe Term) Term)
(declare-fun Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2 (Term Universe Term Term) Term)
; _: (_: a -> prop) -> prop
(declare-fun Tm_arrow_27b09db6c5ccdcdbfd2ca4464a652eec (Term Universe) Term)
(declare-fun Tm_refine_36dae0b734337456b4d34d0e2d358485 (Universe Term) Term)
; interpretation_Tm_arrow_27b09db6c5ccdcdbfd2ca4464a652eec
;;; Fact-ids: Name FStar.Tactics.Effect.tac_wp_t0; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(26,16-27,21); use=FStar.Tactics.Effect.fsti(27,3-27,21)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_27b09db6c5ccdcdbfd2ca4464a652eec @x1 @u2))
     (and
      ;; def=FStar.Tactics.Effect.fsti(26,16-27,21); use=FStar.Tactics.Effect.fsti(27,3-27,21)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Tactics.Effect_interpretation_Tm_arrow_27b09db6c5ccdcdbfd2ca4464a652eec.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_27b09db6c5ccdcdbfd2ca4464a652eec @x1 @u2)))
    :qid FStar.Tactics.Effect_interpretation_Tm_arrow_27b09db6c5ccdcdbfd2ca4464a652eec))
  :named FStar.Tactics.Effect_interpretation_Tm_arrow_27b09db6c5ccdcdbfd2ca4464a652eec))
; Equation for FStar.Tactics.Effect.tac_wp_t
;;; Fact-ids: Name FStar.Tactics.Effect.tac_wp_t; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(34,5-34,13); use=FStar.Tactics.Effect.fsti(34,5-34,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Tactics.Effect.tac_wp_t @u0 @x1)
     (Tm_refine_36dae0b734337456b4d34d0e2d358485 @u0 @x1))
    :pattern ((FStar.Tactics.Effect.tac_wp_t @u0 @x1))
    :qid equation_FStar.Tactics.Effect.tac_wp_t))
  :named equation_FStar.Tactics.Effect.tac_wp_t))
; Equation for FStar.Tactics.Effect.tac_wp_t0
;;; Fact-ids: Name FStar.Tactics.Effect.tac_wp_t0; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(26,5-26,14); use=FStar.Tactics.Effect.fsti(26,5-26,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Tactics.Effect.tac_wp_t0 @u0 @x1)
     (Tm_arrow_27b09db6c5ccdcdbfd2ca4464a652eec @x1 @u0))
    :pattern ((FStar.Tactics.Effect.tac_wp_t0 @u0 @x1))
    :qid equation_FStar.Tactics.Effect.tac_wp_t0))
  :named equation_FStar.Tactics.Effect.tac_wp_t0))
; interpretation_Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2
;;; Fact-ids: Name FStar.Pervasives.pure_bind_wp; Namespace FStar.Pervasives
(assert
 (! ;; def=Prims.fst(335,38-335,57); use=FStar.Pervasives.fsti(197,2-197,15)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2 @x1 @u2 @x3 @x4) @x0)
     (ApplyTT (ApplyTT @x3 @x0) @x4))
    :pattern ((ApplyTT (Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2))
  :named interpretation_Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2))
; kinding_Tm_arrow_27b09db6c5ccdcdbfd2ca4464a652eec
;;; Fact-ids: Name FStar.Tactics.Effect.tac_wp_t0; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(26,16-27,21); use=FStar.Tactics.Effect.fsti(27,3-27,21)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_27b09db6c5ccdcdbfd2ca4464a652eec @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_27b09db6c5ccdcdbfd2ca4464a652eec @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_27b09db6c5ccdcdbfd2ca4464a652eec))
  :named kinding_Tm_arrow_27b09db6c5ccdcdbfd2ca4464a652eec))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.Effect.tac_wp_t; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(34,25-34,60); use=FStar.Tactics.Effect.fsti(34,25-34,60)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_36dae0b734337456b4d34d0e2d358485 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Tactics.Effect.tac_wp_t0 @u2 @x3))
      ;; def=FStar.Tactics.Effect.fsti(31,2-32,47); use=FStar.Tactics.Effect.fsti(34,40-34,56)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x3 @u2))
          (HasType @x5 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x3 @u2))
          ;; def=FStar.Tactics.Effect.fsti(32,4-32,27); use=FStar.Tactics.Effect.fsti(34,40-34,56)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 @x3)
              ;; def=FStar.Tactics.Effect.fsti(32,15-32,18); use=FStar.Tactics.Effect.fsti(34,40-34,56)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(32,15-32,18); use=FStar.Tactics.Effect.fsti(34,40-34,56)
               (ApplyTT @x4 @x6)))
             ;; def=FStar.Tactics.Effect.fsti(32,23-32,26); use=FStar.Tactics.Effect.fsti(34,40-34,56)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(32,23-32,26); use=FStar.Tactics.Effect.fsti(34,40-34,56)
              (ApplyTT @x5 @x6)))
            :qid refinement_interpretation_Tm_refine_36dae0b734337456b4d34d0e2d358485.2))
          ;; def=FStar.Tactics.Effect.fsti(32,33-32,37); use=FStar.Tactics.Effect.fsti(34,40-34,56)
          (Valid
           ;; def=FStar.Tactics.Effect.fsti(32,33-32,37); use=FStar.Tactics.Effect.fsti(34,40-34,56)
           (ApplyTT @x1 @x4)))
         ;; def=FStar.Tactics.Effect.fsti(32,42-32,46); use=FStar.Tactics.Effect.fsti(34,40-34,56)
         (Valid
          ;; def=FStar.Tactics.Effect.fsti(32,42-32,46); use=FStar.Tactics.Effect.fsti(34,40-34,56)
          (ApplyTT @x1 @x5)))
        :qid refinement_interpretation_Tm_refine_36dae0b734337456b4d34d0e2d358485.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_36dae0b734337456b4d34d0e2d358485 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_36dae0b734337456b4d34d0e2d358485))
  :named refinement_interpretation_Tm_refine_36dae0b734337456b4d34d0e2d358485))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.Effect.tac_wp_t; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(34,25-34,60); use=FStar.Tactics.Effect.fsti(34,25-34,60)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_36dae0b734337456b4d34d0e2d358485 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_36dae0b734337456b4d34d0e2d358485 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_36dae0b734337456b4d34d0e2d358485))
  :named refinement_kinding_Tm_refine_36dae0b734337456b4d34d0e2d358485))
; free var typing
;;; Fact-ids: Name FStar.Tactics.Effect.tac_wp_t; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(34,5-34,13); use=FStar.Tactics.Effect.fsti(34,5-34,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.Tactics.Effect.tac_wp_t @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Tactics.Effect.tac_wp_t @u0 @x1))
    :qid typing_FStar.Tactics.Effect.tac_wp_t))
  :named typing_FStar.Tactics.Effect.tac_wp_t))
; free var typing
;;; Fact-ids: Name FStar.Tactics.Effect.tac_wp_t0; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(26,5-26,14); use=FStar.Tactics.Effect.fsti(26,5-26,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.Tactics.Effect.tac_wp_t0 @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Tactics.Effect.tac_wp_t0 @u0 @x1))
    :qid typing_FStar.Tactics.Effect.tac_wp_t0))
  :named typing_FStar.Tactics.Effect.tac_wp_t0))
; typing_Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2
;;; Fact-ids: Name FStar.Pervasives.pure_bind_wp; Namespace FStar.Pervasives
(assert
 (! ;; def=Prims.fst(335,38-335,57); use=FStar.Pervasives.fsti(197,2-197,15)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2))
  :named typing_Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2))
(push) ;; push{1
; universe local constant
(declare-fun uu___45 () Universe)
; universe local constant
(declare-fun uu___46 () Universe)
(declare-fun label_1 () Bool)
; _: a -> tac_wp_t b
(declare-fun Tm_arrow_3218f57076dc4429d99f90b48ad4e017 (Term Universe Term Universe) Term)
; kinding_Tm_arrow_3218f57076dc4429d99f90b48ad4e017
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(48,18-48,68); use=FStar.Tactics.Effect.fsti(48,53-48,68)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_3218f57076dc4429d99f90b48ad4e017 @x0 @u1 @x2 @u3) (Tm_type (U_max @u3 @u1)))
    :pattern
     ((HasType (Tm_arrow_3218f57076dc4429d99f90b48ad4e017 @x0 @u1 @x2 @u3) (Tm_type (U_max @u3 @u1))))
    :qid kinding_Tm_arrow_3218f57076dc4429d99f90b48ad4e017))
  :named kinding_Tm_arrow_3218f57076dc4429d99f90b48ad4e017))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(48,18-48,68); use=FStar.Tactics.Effect.fsti(48,53-48,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_3218f57076dc4429d99f90b48ad4e017 @x2 @u3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_3218f57076dc4429d99f90b48ad4e017 @x2 @u3 @x4 @u5)))
    :qid FStar.Tactics.Effect_pre_typing_Tm_arrow_3218f57076dc4429d99f90b48ad4e017))
  :named FStar.Tactics.Effect_pre_typing_Tm_arrow_3218f57076dc4429d99f90b48ad4e017))
; interpretation_Tm_arrow_3218f57076dc4429d99f90b48ad4e017
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(48,18-48,68); use=FStar.Tactics.Effect.fsti(48,53-48,68)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3218f57076dc4429d99f90b48ad4e017 @x1 @u2 @x3 @u4))
     (and
      ;; def=FStar.Tactics.Effect.fsti(48,18-48,68); use=FStar.Tactics.Effect.fsti(48,53-48,68)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (FStar.Tactics.Effect.tac_wp_t @u2 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Tactics.Effect_interpretation_Tm_arrow_3218f57076dc4429d99f90b48ad4e017.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3218f57076dc4429d99f90b48ad4e017 @x1 @u2 @x3 @u4)))
    :qid FStar.Tactics.Effect_interpretation_Tm_arrow_3218f57076dc4429d99f90b48ad4e017))
  :named FStar.Tactics.Effect_interpretation_Tm_arrow_3218f57076dc4429d99f90b48ad4e017))






; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (wp_f: FStar.Tactics.Effect.tac_wp_t a)
;   (wp_g: (_: a -> FStar.Tactics.Effect.tac_wp_t b)).
;   (* - Could not prove post-condition *)
;   forall (p: (_: b -> Prims.prop)) (q: (_: b -> Prims.prop)).
;     (forall (x: b). p x ==> q x) ==> wp_f (fun r -> wp_g r p) ==> wp_f (fun r -> wp_g r q)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let tac_bind_wp’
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
       (HasType @x0 (Tm_type uu___45))
       (HasType @x1 (Tm_type uu___46))
       (HasType @x2 (FStar.Tactics.Effect.tac_wp_t uu___45 @x0))
       (HasType @x3 (Tm_arrow_3218f57076dc4429d99f90b48ad4e017 @x0 uu___46 @x1 uu___45)))
      ;; def=FStar.Tactics.Effect.fsti(31,2-32,47); use=FStar.Tactics.Effect.fsti(49,2-49,41)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 uu___46))
          (HasType @x5 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 uu___46))
          ;; def=FStar.Tactics.Effect.fsti(32,4-32,27); use=FStar.Tactics.Effect.fsti(49,2-49,41)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 @x1)
              ;; def=FStar.Tactics.Effect.fsti(32,15-32,18); use=FStar.Tactics.Effect.fsti(49,2-49,41)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(32,15-32,18); use=FStar.Tactics.Effect.fsti(49,2-49,41)
               (ApplyTT @x4 @x6)))
             ;; def=FStar.Tactics.Effect.fsti(32,23-32,26); use=FStar.Tactics.Effect.fsti(49,2-49,41)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(32,23-32,26); use=FStar.Tactics.Effect.fsti(49,2-49,41)
              (ApplyTT @x5 @x6)))
            :qid @query.2))
          ;; def=FStar.Tactics.Effect.fsti(49,14-49,41); use=FStar.Tactics.Effect.fsti(49,14-49,41)
          (Valid
           ;; def=FStar.Tactics.Effect.fsti(49,14-49,41); use=FStar.Tactics.Effect.fsti(49,14-49,41)
           (ApplyTT @x2 (Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2 @x0 uu___45 @x3 @x4))))
         ;; def=FStar.Tactics.Effect.fsti(49,14-49,41); use=FStar.Tactics.Effect.fsti(49,14-49,41)
         (or
          label_1
          ;; def=FStar.Tactics.Effect.fsti(49,14-49,41); use=FStar.Tactics.Effect.fsti(49,14-49,41)
          (Valid
           ;; def=FStar.Tactics.Effect.fsti(49,14-49,41); use=FStar.Tactics.Effect.fsti(49,14-49,41)
           (ApplyTT @x2 (Tm_abs_a2073cecc2fa0580dd5eb4af3a9baed2 @x0 uu___45 @x3 @x5)))))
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

; QUERY ID: (FStar.Tactics.Effect.tac_bind_wp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.guard_free (Term) Term)
; free var typing
;;; Fact-ids: Name Prims.guard_free; Namespace Prims
(assert
 (! ;; def=Prims.fst(312,5-312,15); use=Prims.fst(312,5-312,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.guard_free @x0) Prims.prop))
    :pattern ((Prims.guard_free @x0))
    :qid typing_Prims.guard_free))
  :named typing_Prims.guard_free))
(push) ;; push{1
; universe local constant
(declare-fun uu___70 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (a: Type) (wp: FStar.Tactics.Effect.tac_wp_t a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: a -> Prims.prop)) (q: (_: a -> Prims.prop)).
;     (forall (x: a). p x ==> q x) ==>
;     (forall (k: (_: a -> Prims.prop)).
;         (forall (r: a). {:pattern Prims.guard_free (k r)} p r ==> k r) ==> wp k) ==>
;     (forall (k: (_: a -> Prims.prop)).
;         (forall (r: a). {:pattern Prims.guard_free (k r)} q r ==> k r) ==> wp k)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let tac_wp_compact’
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
      (and (HasType @x0 (Tm_type uu___70)) (HasType @x1 (FStar.Tactics.Effect.tac_wp_t uu___70 @x0)))
      ;; def=FStar.Tactics.Effect.fsti(31,2-32,47); use=FStar.Tactics.Effect.fsti(55,2-56,92)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___70))
          (HasType @x3 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___70))
          ;; def=FStar.Tactics.Effect.fsti(32,4-32,27); use=FStar.Tactics.Effect.fsti(55,2-56,92)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 @x0)
              ;; def=FStar.Tactics.Effect.fsti(32,15-32,18); use=FStar.Tactics.Effect.fsti(55,2-56,92)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(32,15-32,18); use=FStar.Tactics.Effect.fsti(55,2-56,92)
               (ApplyTT @x2 @x4)))
             ;; def=FStar.Tactics.Effect.fsti(32,23-32,26); use=FStar.Tactics.Effect.fsti(55,2-56,92)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(32,23-32,26); use=FStar.Tactics.Effect.fsti(55,2-56,92)
              (ApplyTT @x3 @x4)))
            :qid @query.2))
          ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Effect.fsti(56,2-56,92)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___70))
              ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Effect.fsti(56,24-56,83)
              (forall ((@x5 Term))
               (! ;; def=FStar.Tactics.Effect.fsti(56,68-56,82); use=FStar.Tactics.Effect.fsti(56,68-56,82)
                (implies
                 ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.Effect.fsti(56,68-56,74)
                 (Valid
                  ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.Effect.fsti(56,68-56,74)
                  (ApplyTT @x2 @x5))
                 ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Effect.fsti(56,79-56,82)
                 (Valid
                  ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Effect.fsti(56,79-56,82)
                  (ApplyTT @x4 @x5)))
                :pattern ((ApplyTT @x4 @x5))
                :qid @query.4)))
             ;; def=FStar.Tactics.Effect.fsti(56,88-56,92); use=FStar.Tactics.Effect.fsti(56,88-56,92)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(56,88-56,92); use=FStar.Tactics.Effect.fsti(56,88-56,92)
              (ApplyTT @x1 @x4)))
            :qid @query.3)))
         ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Effect.fsti(56,2-56,92)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___70))
             ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Effect.fsti(56,2-56,92)
             (forall ((@x5 Term))
              (! (implies
                ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.Effect.fsti(56,68-56,74)
                (or
                 label_1
                 ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.Effect.fsti(56,68-56,74)
                 (Valid
                  ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.Effect.fsti(56,68-56,74)
                  (ApplyTT @x3 @x5)))
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Effect.fsti(56,79-56,82)
                (Valid
                 ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Effect.fsti(56,79-56,82)
                 (ApplyTT @x4 @x5)))
               :weight 0
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.6)))
            ;; def=FStar.Tactics.Effect.fsti(56,88-56,92); use=FStar.Tactics.Effect.fsti(56,88-56,92)
            (or
             label_2
             ;; def=FStar.Tactics.Effect.fsti(56,88-56,92); use=FStar.Tactics.Effect.fsti(56,88-56,92)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(56,88-56,92); use=FStar.Tactics.Effect.fsti(56,88-56,92)
              (ApplyTT @x1 @x4))))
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

; QUERY ID: (FStar.Tactics.Effect.tac_wp_compact, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; haseq for Tm_refine_36dae0b734337456b4d34d0e2d358485
;;; Fact-ids: Name FStar.Tactics.Effect.tac_wp_t; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(34,25-34,60); use=FStar.Tactics.Effect.fsti(34,25-34,60)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_36dae0b734337456b4d34d0e2d358485 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Tactics.Effect.tac_wp_t0 @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_36dae0b734337456b4d34d0e2d358485 @u0 @x1))))
    :qid haseqTm_refine_36dae0b734337456b4d34d0e2d358485))
  :named haseqTm_refine_36dae0b734337456b4d34d0e2d358485))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___57 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type)
;   (wp_then: FStar.Tactics.Effect.tac_wp_t a)
;   (wp_else: FStar.Tactics.Effect.tac_wp_t a)
;   (b: Prims.bool).
;   (* - Could not prove post-condition *)
;   forall (p: (_: a -> Prims.prop)) (q: (_: a -> Prims.prop)).
;     (forall (x: a). p x ==> q x) ==>
;     (b ==> wp_then p) /\ (~b ==> wp_else p) ==> (b ==> wp_then q) /\ (~b ==> wp_else q)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let tac_if_then_else_wp’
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
       (HasType @x0 (Tm_type uu___57))
       (HasType @x1 (FStar.Tactics.Effect.tac_wp_t uu___57 @x0))
       (HasType @x2 (FStar.Tactics.Effect.tac_wp_t uu___57 @x0))
       (HasType @x3 Prims.bool))
      ;; def=FStar.Tactics.Effect.fsti(31,2-32,47); use=FStar.Tactics.Effect.fsti(73,4-74,40)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___57))
          (HasType @x5 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___57))
          ;; def=FStar.Tactics.Effect.fsti(32,4-32,27); use=FStar.Tactics.Effect.fsti(73,4-74,40)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 @x0)
              ;; def=FStar.Tactics.Effect.fsti(32,15-32,18); use=FStar.Tactics.Effect.fsti(73,4-74,40)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(32,15-32,18); use=FStar.Tactics.Effect.fsti(73,4-74,40)
               (ApplyTT @x4 @x6)))
             ;; def=FStar.Tactics.Effect.fsti(32,23-32,26); use=FStar.Tactics.Effect.fsti(73,4-74,40)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(32,23-32,26); use=FStar.Tactics.Effect.fsti(73,4-74,40)
              (ApplyTT @x5 @x6)))
            :qid @query.2))
          ;; def=FStar.Tactics.Effect.fsti(73,16-73,36); use=FStar.Tactics.Effect.fsti(73,16-73,36)
          (implies
           ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.Effect.fsti(73,17-73,18)
           (BoxBool_proj_0 @x3)
           ;; def=FStar.Tactics.Effect.fsti(73,23-73,35); use=FStar.Tactics.Effect.fsti(73,23-73,35)
           (Valid
            ;; def=FStar.Tactics.Effect.fsti(73,23-73,35); use=FStar.Tactics.Effect.fsti(73,23-73,35)
            (ApplyTT @x1 @x4)))
          ;; def=FStar.Tactics.Effect.fsti(74,16-74,40); use=FStar.Tactics.Effect.fsti(74,16-74,40)
          (implies
           ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=FStar.Tactics.Effect.fsti(74,17-74,22)
           (not
            ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.Effect.fsti(74,20-74,21)
            (BoxBool_proj_0 @x3))
           ;; def=FStar.Tactics.Effect.fsti(74,27-74,39); use=FStar.Tactics.Effect.fsti(74,27-74,39)
           (Valid
            ;; def=FStar.Tactics.Effect.fsti(74,27-74,39); use=FStar.Tactics.Effect.fsti(74,27-74,39)
            (ApplyTT @x2 @x4))))
         ;; def=FStar.Tactics.Effect.fsti(73,16-74,40); use=FStar.Tactics.Effect.fsti(73,16-74,40)
         (and
          (implies
           ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.Effect.fsti(73,17-73,18)
           (BoxBool_proj_0 @x3)
           ;; def=FStar.Tactics.Effect.fsti(73,23-73,35); use=FStar.Tactics.Effect.fsti(73,23-73,35)
           (or
            label_1
            ;; def=FStar.Tactics.Effect.fsti(73,23-73,35); use=FStar.Tactics.Effect.fsti(73,23-73,35)
            (Valid
             ;; def=FStar.Tactics.Effect.fsti(73,23-73,35); use=FStar.Tactics.Effect.fsti(73,23-73,35)
             (ApplyTT @x1 @x5))))
          (implies
           ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=FStar.Tactics.Effect.fsti(74,17-74,22)
           (not
            ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.Effect.fsti(74,20-74,21)
            (BoxBool_proj_0 @x3))
           ;; def=FStar.Tactics.Effect.fsti(74,27-74,39); use=FStar.Tactics.Effect.fsti(74,27-74,39)
           (or
            label_2
            ;; def=FStar.Tactics.Effect.fsti(74,27-74,39); use=FStar.Tactics.Effect.fsti(74,27-74,39)
            (Valid
             ;; def=FStar.Tactics.Effect.fsti(74,27-74,39); use=FStar.Tactics.Effect.fsti(74,27-74,39)
             (ApplyTT @x2 @x5))))))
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

; QUERY ID: (FStar.Tactics.Effect.tac_if_then_else_wp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Tactics.Effect.tac_repr (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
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
; Equation for FStar.Tactics.Effect.tac_repr
;;; Fact-ids: Name FStar.Tactics.Effect.tac_repr; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(36,4-36,12); use=FStar.Tactics.Effect.fsti(36,4-36,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Tactics.Effect.tac_repr @u0 @x1 @x2)
     (Non_total_Tm_arrow_50101622d41f1f80202e8354c35996b7 @x1))
    :pattern ((FStar.Tactics.Effect.tac_repr @u0 @x1 @x2))
    :qid equation_FStar.Tactics.Effect.tac_repr))
  :named equation_FStar.Tactics.Effect.tac_repr))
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
;;; Fact-ids: Name FStar.Tactics.Effect.tac_repr; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(36,4-36,12); use=FStar.Tactics.Effect.fsti(36,4-36,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Tactics.Effect.tac_wp_t @u0 @x1)))
     (HasType (FStar.Tactics.Effect.tac_repr @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((FStar.Tactics.Effect.tac_repr @u0 @x1 @x2))
    :qid typing_FStar.Tactics.Effect.tac_repr))
  :named typing_FStar.Tactics.Effect.tac_repr))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___81 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (wp_f: FStar.Tactics.Effect.tac_wp_t a)
;   (wp_g: FStar.Tactics.Effect.tac_wp_t a)
;   (f: FStar.Tactics.Effect.tac_repr a wp_f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (FStar.Tactics.Effect.tac_repr a wp_g)).
;     (forall (p: (_: a -> Prims.prop)). wp_g p ==> wp_f p) /\
;     (forall (pure_result: FStar.Tactics.Effect.tac_repr a wp_g). p pure_result) ==>
;     (forall (return_val: FStar.Tactics.Effect.tac_repr a wp_g). return_val == f ==> p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let tac_subcomp’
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
       (HasType @x0 (Tm_type uu___81))
       (HasType @x1 (FStar.Tactics.Effect.tac_wp_t uu___81 @x0))
       (HasType @x2 (FStar.Tactics.Effect.tac_wp_t uu___81 @x0))
       (HasType @x3 (FStar.Tactics.Effect.tac_repr uu___81 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero (FStar.Tactics.Effect.tac_repr uu___81 @x0 @x2)))
          ;; def=FStar.Tactics.Effect.fsti(90,19-90,46); use=FStar.Tactics.Effect.fsti(92,4-92,5)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___81))
              ;; def=FStar.Tactics.Effect.fsti(90,29-90,35); use=FStar.Tactics.Effect.fsti(92,4-92,5)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(90,29-90,35); use=FStar.Tactics.Effect.fsti(92,4-92,5)
               (ApplyTT @x2 @x5)))
             ;; def=FStar.Tactics.Effect.fsti(90,40-90,46); use=FStar.Tactics.Effect.fsti(92,4-92,5)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(90,40-90,46); use=FStar.Tactics.Effect.fsti(92,4-92,5)
              (ApplyTT @x1 @x5)))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Effect.fsti(92,4-92,5)
          (forall ((@x5 Term))
           (! (implies
             (or label_1 (HasType @x5 (FStar.Tactics.Effect.tac_repr uu___81 @x0 @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Effect.fsti(92,4-92,5)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Effect.fsti(92,4-92,5)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Effect.fsti(92,4-92,5)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Effect.fsti(92,4-92,5)
               (ApplyTT @x4 @x5)))
            :qid @query.3)))
         ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (FStar.Tactics.Effect.tac_repr uu___81 @x0 @x2))
             ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
             (= @x5 @x3))
            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
            (Valid
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
             (ApplyTT @x4 @x5)))
           :qid @query.4)))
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

; QUERY ID: (FStar.Tactics.Effect.tac_subcomp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; _: a -> tac_wp_t b
(declare-fun Tm_arrow_3218f57076dc4429d99f90b48ad4e017 (Term Universe Term Universe) Term)
; x: a -> tac_repr b (wp_g x)
(declare-fun Tm_arrow_cddcd6ce260cff33192ecc147544c408 (Term Universe Term Term Universe) Term)
; interpretation_Tm_arrow_3218f57076dc4429d99f90b48ad4e017
;;; Fact-ids: Name FStar.Tactics.Effect.tac_bind_wp; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(48,18-48,68); use=FStar.Tactics.Effect.fsti(48,53-48,68)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3218f57076dc4429d99f90b48ad4e017 @x1 @u2 @x3 @u4))
     (and
      ;; def=FStar.Tactics.Effect.fsti(48,18-48,68); use=FStar.Tactics.Effect.fsti(48,53-48,68)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (FStar.Tactics.Effect.tac_wp_t @u2 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Tactics.Effect_interpretation_Tm_arrow_3218f57076dc4429d99f90b48ad4e017.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3218f57076dc4429d99f90b48ad4e017 @x1 @u2 @x3 @u4)))
    :qid FStar.Tactics.Effect_interpretation_Tm_arrow_3218f57076dc4429d99f90b48ad4e017))
  :named FStar.Tactics.Effect_interpretation_Tm_arrow_3218f57076dc4429d99f90b48ad4e017))
; interpretation_Tm_arrow_cddcd6ce260cff33192ecc147544c408
;;; Fact-ids: Name FStar.Tactics.Effect.tac_bind; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(60,14-64,33); use=FStar.Tactics.Effect.fsti(64,9-64,33)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_cddcd6ce260cff33192ecc147544c408 @x1 @u2 @x3 @x4 @u5))
     (and
      ;; def=FStar.Tactics.Effect.fsti(60,14-64,33); use=FStar.Tactics.Effect.fsti(64,9-64,33)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         (HasType (ApplyTT @x0 @x6) (FStar.Tactics.Effect.tac_repr @u2 @x3 (ApplyTT @x4 @x6))))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Tactics.Effect_interpretation_Tm_arrow_cddcd6ce260cff33192ecc147544c408.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_cddcd6ce260cff33192ecc147544c408 @x1 @u2 @x3 @x4 @u5)))
    :qid FStar.Tactics.Effect_interpretation_Tm_arrow_cddcd6ce260cff33192ecc147544c408))
  :named FStar.Tactics.Effect_interpretation_Tm_arrow_cddcd6ce260cff33192ecc147544c408))
; kinding_Tm_arrow_cddcd6ce260cff33192ecc147544c408
;;; Fact-ids: Name FStar.Tactics.Effect.tac_bind; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(60,14-64,33); use=FStar.Tactics.Effect.fsti(64,9-64,33)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (HasType (Tm_arrow_cddcd6ce260cff33192ecc147544c408 @x0 @u1 @x2 @x3 @u4) (Tm_type @u4))
    :pattern
     ((HasType (Tm_arrow_cddcd6ce260cff33192ecc147544c408 @x0 @u1 @x2 @x3 @u4) (Tm_type @u4)))
    :qid kinding_Tm_arrow_cddcd6ce260cff33192ecc147544c408))
  :named kinding_Tm_arrow_cddcd6ce260cff33192ecc147544c408))
(push) ;; push{1
; universe local constant
(declare-fun uu___56 () Universe)
; universe local constant
(declare-fun uu___57 () Universe)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (wp_f: (_: b -> FStar.Tactics.Effect.tac_wp_t a))
;   (f: (x: b -> FStar.Tactics.Effect.tac_repr a (wp_f x))).
;   (* - Could not prove post-condition *)
;   forall (p: (_: a -> Prims.prop)) (q: (_: a -> Prims.prop)).
;     (forall (x: a). p x ==> q x) ==> (forall (x: b). wp_f x p) ==> (forall (x: b). wp_f x q)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let tac_close’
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
       (HasType @x0 (Tm_type uu___56))
       (HasType @x1 (Tm_type uu___57))
       (HasType @x2 (Tm_arrow_3218f57076dc4429d99f90b48ad4e017 @x1 uu___56 @x0 uu___57))
       (HasType @x3 (Tm_arrow_cddcd6ce260cff33192ecc147544c408 @x1 uu___56 @x0 @x2 uu___57)))
      ;; def=FStar.Tactics.Effect.fsti(31,2-32,47); use=FStar.Tactics.Effect.fsti(98,2-98,52)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___56))
          (HasType @x5 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___56))
          ;; def=FStar.Tactics.Effect.fsti(32,4-32,27); use=FStar.Tactics.Effect.fsti(98,2-98,52)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 @x0)
              ;; def=FStar.Tactics.Effect.fsti(32,15-32,18); use=FStar.Tactics.Effect.fsti(98,2-98,52)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(32,15-32,18); use=FStar.Tactics.Effect.fsti(98,2-98,52)
               (ApplyTT @x4 @x6)))
             ;; def=FStar.Tactics.Effect.fsti(32,23-32,26); use=FStar.Tactics.Effect.fsti(98,2-98,52)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(32,23-32,26); use=FStar.Tactics.Effect.fsti(98,2-98,52)
              (ApplyTT @x5 @x6)))
            :qid @query.2))
          ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Effect.fsti(98,26-98,51)
          (forall ((@x6 Term))
           (! (implies
             (HasType @x6 @x1)
             ;; def=FStar.Tactics.Effect.fsti(98,40-98,51); use=FStar.Tactics.Effect.fsti(98,40-98,51)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(98,40-98,51); use=FStar.Tactics.Effect.fsti(98,40-98,51)
              (ApplyTT (ApplyTT @x2 @x6) @x4)))
            :qid @query.3)))
         ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Effect.fsti(98,26-98,51)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 @x1)
            ;; def=FStar.Tactics.Effect.fsti(98,40-98,51); use=FStar.Tactics.Effect.fsti(98,40-98,51)
            (or
             label_1
             ;; def=FStar.Tactics.Effect.fsti(98,40-98,51); use=FStar.Tactics.Effect.fsti(98,40-98,51)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(98,40-98,51); use=FStar.Tactics.Effect.fsti(98,40-98,51)
              (ApplyTT (ApplyTT @x2 @x6) @x5))))
           :qid @query.4)))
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

; QUERY ID: (FStar.Tactics.Effect.tac_close, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___246 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type)
;   (wp_f: FStar.Tactics.Effect.tac_wp_t a)
;   (wp_g: FStar.Tactics.Effect.tac_wp_t a)
;   (p: Prims.pure_post (FStar.Tactics.Effect.tac_repr a wp_g))
;   (q: Prims.pure_post (FStar.Tactics.Effect.tac_repr a wp_g)).
;   (forall (x: FStar.Tactics.Effect.tac_repr a wp_g). p x ==> q x) ==>
;   (forall (p: (_: a -> Prims.prop)). wp_g p ==> wp_f p) /\
;   (forall (pure_result: FStar.Tactics.Effect.tac_repr a wp_g). p pure_result) ==>
;   (forall (p: (_: a -> Prims.prop)). wp_g p ==> wp_f p) /\
;   (forall (pure_result: FStar.Tactics.Effect.tac_repr a wp_g). q pure_result)
; Context: While encoding a query
; While checking the subcomp combinator
; While checking layered effect definition ‘FStar.Tactics.Effect.TAC’
; While typechecking the top-level declaration ‘layered_effect { FStar.Tactics.Effect.TAC ... }’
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
       (HasType @x0 (Tm_type uu___246))
       (HasType @x1 (FStar.Tactics.Effect.tac_wp_t uu___246 @x0))
       (HasType @x2 (FStar.Tactics.Effect.tac_wp_t uu___246 @x0))
       (HasType @x3 (Prims.pure_post U_zero (FStar.Tactics.Effect.tac_repr uu___246 @x0 @x2)))
       (HasType @x4 (Prims.pure_post U_zero (FStar.Tactics.Effect.tac_repr uu___246 @x0 @x2)))
       ;; def=Prims.fst(300,28-300,55); use=Prims.fst(300,28-300,55)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (FStar.Tactics.Effect.tac_repr uu___246 @x0 @x2))
           ;; def=Prims.fst(300,43-300,46); use=Prims.fst(300,43-300,46)
           (Valid
            ;; def=Prims.fst(300,43-300,46); use=Prims.fst(300,43-300,46)
            (ApplyTT @x3 @x5)))
          ;; def=Prims.fst(300,51-300,54); use=Prims.fst(300,51-300,54)
          (Valid
           ;; def=Prims.fst(300,51-300,54); use=Prims.fst(300,51-300,54)
           (ApplyTT @x4 @x5)))
         :qid @query.1))
       ;; def=FStar.Tactics.Effect.fsti(90,19-90,46); use=FStar.Tactics.Effect.fsti(111,17-111,28)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___246))
           ;; def=FStar.Tactics.Effect.fsti(90,29-90,35); use=FStar.Tactics.Effect.fsti(111,17-111,28)
           (Valid
            ;; def=FStar.Tactics.Effect.fsti(90,29-90,35); use=FStar.Tactics.Effect.fsti(111,17-111,28)
            (ApplyTT @x2 @x5)))
          ;; def=FStar.Tactics.Effect.fsti(90,40-90,46); use=FStar.Tactics.Effect.fsti(111,17-111,28)
          (Valid
           ;; def=FStar.Tactics.Effect.fsti(90,40-90,46); use=FStar.Tactics.Effect.fsti(111,17-111,28)
           (ApplyTT @x1 @x5)))
         :qid @query.2))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Effect.fsti(111,17-111,28)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 (FStar.Tactics.Effect.tac_repr uu___246 @x0 @x2))
          ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Effect.fsti(111,17-111,28)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Effect.fsti(111,17-111,28)
           (ApplyTT @x3 @x5)))
         :qid @query.3)))
      ;; def=Prims.fst(409,29-409,97); use=FStar.Tactics.Effect.fsti(111,17-111,28)
      (and
       ;; def=FStar.Tactics.Effect.fsti(90,19-90,46); use=FStar.Tactics.Effect.fsti(111,17-111,28)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___246))
           ;; def=FStar.Tactics.Effect.fsti(90,29-90,35); use=FStar.Tactics.Effect.fsti(111,17-111,28)
           (Valid
            ;; def=FStar.Tactics.Effect.fsti(90,29-90,35); use=FStar.Tactics.Effect.fsti(111,17-111,28)
            (ApplyTT @x2 @x5)))
          ;; def=FStar.Tactics.Effect.fsti(90,40-90,46); use=FStar.Tactics.Effect.fsti(111,17-111,28)
          (or
           label_1
           ;; def=FStar.Tactics.Effect.fsti(90,40-90,46); use=FStar.Tactics.Effect.fsti(111,17-111,28)
           (Valid
            ;; def=FStar.Tactics.Effect.fsti(90,40-90,46); use=FStar.Tactics.Effect.fsti(111,17-111,28)
            (ApplyTT @x1 @x5))))
         :qid @query.4))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Effect.fsti(111,17-111,28)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 (FStar.Tactics.Effect.tac_repr uu___246 @x0 @x2))
          ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Effect.fsti(111,17-111,28)
          (or
           label_2
           ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Effect.fsti(111,17-111,28)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Effect.fsti(111,17-111,28)
            (ApplyTT @x4 @x5))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Tactics.Effect.TAC, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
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
(declare-fun uu___367 () Universe)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type)
;   (wp_then: FStar.Tactics.Effect.tac_wp_t a)
;   (wp_else: FStar.Tactics.Effect.tac_wp_t a)
;   (f: FStar.Tactics.Effect.tac_repr a wp_then)
;   (g: FStar.Tactics.Effect.tac_repr a wp_else)
;   (p: Prims.bool)
;   (_: Prims.squash p)
;   (p: (_: a -> Prims.prop)).
;   (forall (k: (_: a -> Prims.prop)).
;       (forall (r: a). {:pattern Prims.guard_free (k r)} p r ==> k r) ==>
;       (p ==> wp_then k) /\ (~p ==> wp_else k)) ==>
;   wp_then p
; Context: While encoding a query
; While checking if-then-else soundness
; While checking layered effect definition ‘FStar.Tactics.Effect.TAC’
; While typechecking the top-level declaration ‘layered_effect { FStar.Tactics.Effect.TAC ... }’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___367))
       (HasType @x1 (FStar.Tactics.Effect.tac_wp_t uu___367 @x0))
       (HasType @x2 (FStar.Tactics.Effect.tac_wp_t uu___367 @x0))
       (HasType @x3 (FStar.Tactics.Effect.tac_repr uu___367 @x0 @x1))
       (HasType @x4 (FStar.Tactics.Effect.tac_repr uu___367 @x0 @x2))
       (HasType @x5 Prims.bool)
       (HasType @x6 (Prims.squash (Prims.b2t @x5)))
       (HasType @x7 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___367))
       ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Effect.fsti(83,16-83,30)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___367))
           ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Effect.fsti(83,16-83,30)
           (forall ((@x9 Term))
            (! ;; def=FStar.Tactics.Effect.fsti(56,68-56,82); use=FStar.Tactics.Effect.fsti(83,16-83,30)
             (implies
              ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.Effect.fsti(83,16-83,30)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.Effect.fsti(83,16-83,30)
               (ApplyTT @x7 @x9))
              ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Effect.fsti(83,16-83,30)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Effect.fsti(83,16-83,30)
               (ApplyTT @x8 @x9)))
             :pattern ((ApplyTT @x8 @x9))
             :qid @query.2)))
          ;; def=FStar.Tactics.Effect.fsti(73,16-74,40); use=FStar.Tactics.Effect.fsti(83,34-83,53)
          (and
           ;; def=FStar.Tactics.Effect.fsti(73,16-73,36); use=FStar.Tactics.Effect.fsti(83,34-83,53)
           (implies
            ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.Effect.fsti(83,34-83,53)
            (BoxBool_proj_0 @x5)
            ;; def=FStar.Tactics.Effect.fsti(73,23-73,35); use=FStar.Tactics.Effect.fsti(83,34-83,53)
            (Valid
             ;; def=FStar.Tactics.Effect.fsti(73,23-73,35); use=FStar.Tactics.Effect.fsti(83,34-83,53)
             (ApplyTT @x1 @x8)))
           ;; def=FStar.Tactics.Effect.fsti(74,16-74,40); use=FStar.Tactics.Effect.fsti(83,34-83,53)
           (implies
            ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=FStar.Tactics.Effect.fsti(83,34-83,53)
            (not
             ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.Effect.fsti(83,34-83,53)
             (BoxBool_proj_0 @x5))
            ;; def=FStar.Tactics.Effect.fsti(74,27-74,39); use=FStar.Tactics.Effect.fsti(83,34-83,53)
            (Valid
             ;; def=FStar.Tactics.Effect.fsti(74,27-74,39); use=FStar.Tactics.Effect.fsti(83,34-83,53)
             (ApplyTT @x2 @x8)))))
         :qid @query.1)))
      ;; def=FStar.Tactics.Effect.fsti(90,40-90,46); use=FStar.Tactics.Effect.fsti(111,17-111,28)
      (or
       label_1
       ;; def=FStar.Tactics.Effect.fsti(90,40-90,46); use=FStar.Tactics.Effect.fsti(111,17-111,28)
       (Valid
        ;; def=FStar.Tactics.Effect.fsti(90,40-90,46); use=FStar.Tactics.Effect.fsti(111,17-111,28)
        (ApplyTT @x1 @x7))))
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

; QUERY ID: (FStar.Tactics.Effect.TAC, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___367 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_de09779676242898794a0b057d5f5bb4 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(110,22-110,38); use=FStar.Tactics.Effect.fsti(110,22-110,38)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_de09779676242898794a0b057d5f5bb4 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_de09779676242898794a0b057d5f5bb4 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_de09779676242898794a0b057d5f5bb4))
  :named refinement_kinding_Tm_refine_de09779676242898794a0b057d5f5bb4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(110,22-110,38); use=FStar.Tactics.Effect.fsti(110,22-110,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_de09779676242898794a0b057d5f5bb4 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Tactics.Effect.fsti(110,22-110,38); use=FStar.Tactics.Effect.fsti(110,22-110,38)
      (not (BoxBool_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_de09779676242898794a0b057d5f5bb4 @x2)))
    :qid refinement_interpretation_Tm_refine_de09779676242898794a0b057d5f5bb4))
  :named refinement_interpretation_Tm_refine_de09779676242898794a0b057d5f5bb4))
; haseq for Tm_refine_de09779676242898794a0b057d5f5bb4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(110,22-110,38); use=FStar.Tactics.Effect.fsti(110,22-110,38)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_de09779676242898794a0b057d5f5bb4 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_de09779676242898794a0b057d5f5bb4 @x0))))
    :qid haseqTm_refine_de09779676242898794a0b057d5f5bb4))
  :named haseqTm_refine_de09779676242898794a0b057d5f5bb4))


; Encoding query formula : forall (a: Type)
;   (wp_then: FStar.Tactics.Effect.tac_wp_t a)
;   (wp_else: FStar.Tactics.Effect.tac_wp_t a)
;   (f: FStar.Tactics.Effect.tac_repr a wp_then)
;   (g: FStar.Tactics.Effect.tac_repr a wp_else)
;   (p: Prims.bool)
;   (_: _: Prims.unit{~p})
;   (p: (_: a -> Prims.prop)).
;   (forall (k: (_: a -> Prims.prop)).
;       (forall (r: a). {:pattern Prims.guard_free (k r)} p r ==> k r) ==>
;       (p ==> wp_then k) /\ (~p ==> wp_else k)) ==>
;   wp_else p
; Context: While encoding a query
; While checking if-then-else soundness
; While checking layered effect definition ‘FStar.Tactics.Effect.TAC’
; While typechecking the top-level declaration ‘layered_effect { FStar.Tactics.Effect.TAC ... }’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___367))
       (HasType @x1 (FStar.Tactics.Effect.tac_wp_t uu___367 @x0))
       (HasType @x2 (FStar.Tactics.Effect.tac_wp_t uu___367 @x0))
       (HasType @x3 (FStar.Tactics.Effect.tac_repr uu___367 @x0 @x1))
       (HasType @x4 (FStar.Tactics.Effect.tac_repr uu___367 @x0 @x2))
       (HasType @x5 Prims.bool)
       (HasType @x6 (Tm_refine_de09779676242898794a0b057d5f5bb4 @x5))
       (HasType @x7 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___367))
       ;; def=FStar.Tactics.Effect.fsti(56,2-56,92); use=FStar.Tactics.Effect.fsti(83,16-83,30)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___367))
           ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=FStar.Tactics.Effect.fsti(83,16-83,30)
           (forall ((@x9 Term))
            (! ;; def=FStar.Tactics.Effect.fsti(56,68-56,82); use=FStar.Tactics.Effect.fsti(83,16-83,30)
             (implies
              ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.Effect.fsti(83,16-83,30)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(56,68-56,74); use=FStar.Tactics.Effect.fsti(83,16-83,30)
               (ApplyTT @x7 @x9))
              ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Effect.fsti(83,16-83,30)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=FStar.Tactics.Effect.fsti(83,16-83,30)
               (ApplyTT @x8 @x9)))
             :pattern ((ApplyTT @x8 @x9))
             :qid @query.2)))
          ;; def=FStar.Tactics.Effect.fsti(73,16-74,40); use=FStar.Tactics.Effect.fsti(83,34-83,53)
          (and
           ;; def=FStar.Tactics.Effect.fsti(73,16-73,36); use=FStar.Tactics.Effect.fsti(83,34-83,53)
           (implies
            ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.Effect.fsti(83,34-83,53)
            (BoxBool_proj_0 @x5)
            ;; def=FStar.Tactics.Effect.fsti(73,23-73,35); use=FStar.Tactics.Effect.fsti(83,34-83,53)
            (Valid
             ;; def=FStar.Tactics.Effect.fsti(73,23-73,35); use=FStar.Tactics.Effect.fsti(83,34-83,53)
             (ApplyTT @x1 @x8)))
           ;; def=FStar.Tactics.Effect.fsti(74,16-74,40); use=FStar.Tactics.Effect.fsti(83,34-83,53)
           (implies
            ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=FStar.Tactics.Effect.fsti(83,34-83,53)
            (not
             ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=FStar.Tactics.Effect.fsti(83,34-83,53)
             (BoxBool_proj_0 @x5))
            ;; def=FStar.Tactics.Effect.fsti(74,27-74,39); use=FStar.Tactics.Effect.fsti(83,34-83,53)
            (Valid
             ;; def=FStar.Tactics.Effect.fsti(74,27-74,39); use=FStar.Tactics.Effect.fsti(83,34-83,53)
             (ApplyTT @x2 @x8)))))
         :qid @query.1)))
      ;; def=FStar.Tactics.Effect.fsti(90,40-90,46); use=FStar.Tactics.Effect.fsti(111,17-111,28)
      (or
       label_1
       ;; def=FStar.Tactics.Effect.fsti(90,40-90,46); use=FStar.Tactics.Effect.fsti(111,17-111,28)
       (Valid
        ;; def=FStar.Tactics.Effect.fsti(90,40-90,46); use=FStar.Tactics.Effect.fsti(111,17-111,28)
        (ApplyTT @x2 @x7))))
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

; QUERY ID: (FStar.Tactics.Effect.TAC, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___502 () Universe)
; universe local constant
(declare-fun uu___503 () Universe)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (wp: (x: b -> FStar.Tactics.Effect.tac_wp_t a))
;   (f: (x: b -> FStar.Tactics.Effect.tac_repr a (wp x))).
;   (* - Could not prove post-condition *)
;   forall (p: (_: a -> Prims.prop)) (q: (_: a -> Prims.prop)).
;     (forall (x: a). p x ==> q x) ==> (forall (x: b). wp x p) ==> (forall (x: b). wp x q)
; Context: While encoding a query
; While checking combinator close = ([uu___502, uu___503], fun a b wp _ -> FStar.Tactics.Effect.tac_repr a (fun post -> forall (x: b). wp x post))
; While checking the close combinator
; While checking layered effect definition ‘FStar.Tactics.Effect.TAC’
; While typechecking the top-level declaration ‘layered_effect { FStar.Tactics.Effect.TAC ... }’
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
       (HasType @x0 (Tm_type uu___502))
       (HasType @x1 (Tm_type uu___503))
       (HasType @x2 (Tm_arrow_3218f57076dc4429d99f90b48ad4e017 @x1 uu___502 @x0 uu___503))
       (HasType @x3 (Tm_arrow_cddcd6ce260cff33192ecc147544c408 @x1 uu___502 @x0 @x2 uu___503)))
      ;; def=FStar.Tactics.Effect.fsti(31,2-32,47); use=FStar.Tactics.Effect.fsti(112,17-112,26)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___502))
          (HasType @x5 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___502))
          ;; def=FStar.Tactics.Effect.fsti(32,4-32,27); use=FStar.Tactics.Effect.fsti(112,17-112,26)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 @x0)
              ;; def=FStar.Tactics.Effect.fsti(32,15-32,18); use=FStar.Tactics.Effect.fsti(112,17-112,26)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(32,15-32,18); use=FStar.Tactics.Effect.fsti(112,17-112,26)
               (ApplyTT @x4 @x6)))
             ;; def=FStar.Tactics.Effect.fsti(32,23-32,26); use=FStar.Tactics.Effect.fsti(112,17-112,26)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(32,23-32,26); use=FStar.Tactics.Effect.fsti(112,17-112,26)
              (ApplyTT @x5 @x6)))
            :qid @query.2))
          ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Effect.fsti(112,17-112,26)
          (forall ((@x6 Term))
           (! (implies
             (HasType @x6 @x1)
             ;; def=FStar.Tactics.Effect.fsti(98,40-98,51); use=FStar.Tactics.Effect.fsti(112,17-112,26)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(98,40-98,51); use=FStar.Tactics.Effect.fsti(112,17-112,26)
              (ApplyTT (ApplyTT @x2 @x6) @x4)))
            :qid @query.3)))
         ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Effect.fsti(112,17-112,26)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 @x1)
            ;; def=FStar.Tactics.Effect.fsti(98,40-98,51); use=FStar.Tactics.Effect.fsti(112,17-112,26)
            (or
             label_1
             ;; def=FStar.Tactics.Effect.fsti(98,40-98,51); use=FStar.Tactics.Effect.fsti(112,17-112,26)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(98,40-98,51); use=FStar.Tactics.Effect.fsti(112,17-112,26)
              (ApplyTT (ApplyTT @x2 @x6) @x5))))
           :qid @query.4)))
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

; QUERY ID: (FStar.Tactics.Effect.TAC, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___502 () Universe)
; universe local constant
(declare-fun uu___503 () Universe)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (wp: (x: b -> FStar.Tactics.Effect.tac_wp_t a))
;   (p: (_: a -> Prims.prop))
;   (q: (_: a -> Prims.prop)).
;   (forall (x: a). p x ==> q x) ==> (forall (x: b). wp x p) ==> (forall (x: b). wp x q)
; Context: While encoding a query
; While checking the close combinator
; While checking layered effect definition ‘FStar.Tactics.Effect.TAC’
; While typechecking the top-level declaration ‘layered_effect { FStar.Tactics.Effect.TAC ... }’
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
       (HasType @x0 (Tm_type uu___502))
       (HasType @x1 (Tm_type uu___503))
       (HasType @x2 (Tm_arrow_3218f57076dc4429d99f90b48ad4e017 @x1 uu___502 @x0 uu___503))
       (HasType @x3 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___502))
       (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___502))
       ;; def=FStar.Tactics.Effect.fsti(32,4-32,27); use=FStar.Tactics.Effect.fsti(32,4-32,27)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 @x0)
           ;; def=FStar.Tactics.Effect.fsti(32,15-32,18); use=FStar.Tactics.Effect.fsti(32,15-32,18)
           (Valid
            ;; def=FStar.Tactics.Effect.fsti(32,15-32,18); use=FStar.Tactics.Effect.fsti(32,15-32,18)
            (ApplyTT @x3 @x5)))
          ;; def=FStar.Tactics.Effect.fsti(32,23-32,26); use=FStar.Tactics.Effect.fsti(32,23-32,26)
          (Valid
           ;; def=FStar.Tactics.Effect.fsti(32,23-32,26); use=FStar.Tactics.Effect.fsti(32,23-32,26)
           (ApplyTT @x4 @x5)))
         :qid @query.1))
       ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Effect.fsti(112,17-112,26)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 @x1)
          ;; def=FStar.Tactics.Effect.fsti(98,40-98,51); use=FStar.Tactics.Effect.fsti(112,17-112,26)
          (Valid
           ;; def=FStar.Tactics.Effect.fsti(98,40-98,51); use=FStar.Tactics.Effect.fsti(112,17-112,26)
           (ApplyTT (ApplyTT @x2 @x5) @x3)))
         :qid @query.2)))
      ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Effect.fsti(112,17-112,26)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         ;; def=FStar.Tactics.Effect.fsti(98,40-98,51); use=FStar.Tactics.Effect.fsti(112,17-112,26)
         (or
          label_1
          ;; def=FStar.Tactics.Effect.fsti(98,40-98,51); use=FStar.Tactics.Effect.fsti(112,17-112,26)
          (Valid
           ;; def=FStar.Tactics.Effect.fsti(98,40-98,51); use=FStar.Tactics.Effect.fsti(112,17-112,26)
           (ApplyTT (ApplyTT @x2 @x5) @x4))))
        :qid @query.3)))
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

; QUERY ID: (FStar.Tactics.Effect.TAC, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___502 () Universe)
; universe local constant
(declare-fun uu___503 () Universe)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (wp: (x: b -> FStar.Tactics.Effect.tac_wp_t a))
;   (x: b)
;   (p: (_: a -> Prims.prop)).
;   (forall (x: b). wp x p) ==> wp x p
; Context: While encoding a query
; While checking the soundness of the close combinator
; While checking layered effect definition ‘FStar.Tactics.Effect.TAC’
; While typechecking the top-level declaration ‘layered_effect { FStar.Tactics.Effect.TAC ... }’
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
       (HasType @x0 (Tm_type uu___502))
       (HasType @x1 (Tm_type uu___503))
       (HasType @x2 (Tm_arrow_3218f57076dc4429d99f90b48ad4e017 @x1 uu___502 @x0 uu___503))
       (HasType @x3 @x1)
       (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___502))
       ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=FStar.Tactics.Effect.fsti(112,17-112,26)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 @x1)
          ;; def=FStar.Tactics.Effect.fsti(98,40-98,51); use=FStar.Tactics.Effect.fsti(112,17-112,26)
          (Valid
           ;; def=FStar.Tactics.Effect.fsti(98,40-98,51); use=FStar.Tactics.Effect.fsti(112,17-112,26)
           (ApplyTT (ApplyTT @x2 @x5) @x4)))
         :qid @query.1)))
      ;; def=FStar.Tactics.Effect.fsti(90,40-90,46); use=FStar.Tactics.Effect.fsti(111,17-111,28)
      (or
       label_1
       ;; def=FStar.Tactics.Effect.fsti(90,40-90,46); use=FStar.Tactics.Effect.fsti(111,17-111,28)
       (Valid
        ;; def=FStar.Tactics.Effect.fsti(90,40-90,46); use=FStar.Tactics.Effect.fsti(111,17-111,28)
        (ApplyTT (ApplyTT @x2 @x3) @x4))))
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

; QUERY ID: (FStar.Tactics.Effect.TAC, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___55 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (a: Type) (pre: Prims.prop) (post: (_: a -> Prims.prop)).
;   (* - Subtyping check failed\n  - Expected type wp: tac_wp_t0 a {tac_wp_monotonic wp}\n    got type post': (_: a -> Prims.prop) -> Prims.prop *)
;   forall (p: (_: a -> Prims.prop)) (q: (_: a -> Prims.prop)).
;     (forall (x: a). p x ==> q x) ==>
;     pre /\ (forall (r: a). post r ==> p r) ==> pre /\ (forall (r: a). post r ==> q r)
; Context: While encoding a query
; While typechecking the top-level declaration ‘effect FStar.Tactics.Effect.TacH a pre post = FStar.Tactics.Effect.TAC a’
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
       (HasType @x0 (Tm_type uu___55))
       (HasType @x1 Prims.prop)
       (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___55)))
      ;; def=FStar.Tactics.Effect.fsti(31,2-32,47); use=FStar.Tactics.Effect.fsti(116,7-116,11)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___55))
          (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___55))
          ;; def=FStar.Tactics.Effect.fsti(32,4-32,27); use=FStar.Tactics.Effect.fsti(116,7-116,11)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 @x0)
              ;; def=FStar.Tactics.Effect.fsti(32,15-32,18); use=FStar.Tactics.Effect.fsti(116,7-116,11)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(32,15-32,18); use=FStar.Tactics.Effect.fsti(116,7-116,11)
               (ApplyTT @x3 @x5)))
             ;; def=FStar.Tactics.Effect.fsti(32,23-32,26); use=FStar.Tactics.Effect.fsti(116,7-116,11)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(32,23-32,26); use=FStar.Tactics.Effect.fsti(116,7-116,11)
              (ApplyTT @x4 @x5)))
            :qid @query.2))
          ;; def=FStar.Tactics.Effect.fsti(116,22-116,25); use=FStar.Tactics.Effect.fsti(117,24-117,27)
          (Valid
           ;; def=FStar.Tactics.Effect.fsti(116,22-116,25); use=FStar.Tactics.Effect.fsti(117,24-117,27)
           @x1)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Effect.fsti(116,7-116,11)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 @x0)
              ;; def=FStar.Tactics.Effect.fsti(117,42-117,48); use=FStar.Tactics.Effect.fsti(116,7-116,11)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,42-117,48); use=FStar.Tactics.Effect.fsti(116,7-116,11)
               (ApplyTT @x2 @x5)))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Effect.fsti(116,7-116,11)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Effect.fsti(116,7-116,11)
              (ApplyTT @x3 @x5)))
            :qid @query.3)))
         ;; def=FStar.Tactics.Effect.fsti(117,24-117,61); use=FStar.Tactics.Effect.fsti(116,7-116,11)
         (and
          ;; def=FStar.Tactics.Effect.fsti(116,22-116,25); use=FStar.Tactics.Effect.fsti(117,24-117,27)
          (or
           label_1
           ;; def=FStar.Tactics.Effect.fsti(116,22-116,25); use=FStar.Tactics.Effect.fsti(117,24-117,27)
           (Valid
            ;; def=FStar.Tactics.Effect.fsti(116,22-116,25); use=FStar.Tactics.Effect.fsti(117,24-117,27)
            @x1))
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=FStar.Tactics.Effect.fsti(116,7-116,11)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 @x0)
              ;; def=FStar.Tactics.Effect.fsti(117,42-117,48); use=FStar.Tactics.Effect.fsti(116,7-116,11)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,42-117,48); use=FStar.Tactics.Effect.fsti(116,7-116,11)
               (ApplyTT @x2 @x5)))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Effect.fsti(117,24-117,61)
             (or
              label_2
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Effect.fsti(116,7-116,11)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=FStar.Tactics.Effect.fsti(116,7-116,11)
               (ApplyTT @x4 @x5))))
            :qid @query.4))))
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

; QUERY ID: (FStar.Tactics.Effect.TacH, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.pure_pre () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.pure_wp_ (Universe Term) Term)
(declare-fun Prims.pure_wp_monotonic (Universe Term Term) Term)
(declare-fun Tm_abs_73759c04f27325db967398642c51c66e (Term Universe Term) Term)
; _: pure_post a -> pure_pre
(declare-fun Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6 (Universe Term) Term)
(declare-fun Tm_refine_2f3bca8c03ad80ab9e68d9dffe457885 (Universe Term) Term)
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
; function token typing
;;; Fact-ids: Name Prims.pure_pre; Namespace Prims
(assert
 (! (HasType Prims.pure_pre (Tm_type U_zero)) :named function_token_typing_Prims.pure_pre))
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
; interpretation_Tm_abs_73759c04f27325db967398642c51c66e
;;; Fact-ids: Name FStar.Pervasives.pure_null_wp; Namespace FStar.Pervasives
(assert
 (! ;; def=Prims.fst(419,66-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (= (ApplyTT (Tm_abs_73759c04f27325db967398642c51c66e @x1 @u2 @x3) @x0) (ApplyTT @x3 @x0))
    :pattern ((ApplyTT (Tm_abs_73759c04f27325db967398642c51c66e @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_73759c04f27325db967398642c51c66e))
  :named interpretation_Tm_abs_73759c04f27325db967398642c51c66e))
; kinding_Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6
;;; Fact-ids: Name Prims.pure_wp'; Namespace Prims
(assert
 (! ;; def=Prims.fst(291,25-291,48); use=Prims.fst(291,25-291,48)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6))
  :named kinding_Tm_arrow_d15ca2fd8c86ad6cfc361060ea85a5d6))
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
; refinement kinding
;;; Fact-ids: Name Prims.pure_wp; Namespace Prims
(assert
 (! ;; def=Prims.fst(305,24-305,61); use=Prims.fst(305,24-305,61)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_2f3bca8c03ad80ab9e68d9dffe457885 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_2f3bca8c03ad80ab9e68d9dffe457885 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_2f3bca8c03ad80ab9e68d9dffe457885))
  :named refinement_kinding_Tm_refine_2f3bca8c03ad80ab9e68d9dffe457885))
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
; typing_Tm_abs_73759c04f27325db967398642c51c66e
;;; Fact-ids: Name FStar.Pervasives.pure_null_wp; Namespace FStar.Pervasives
(assert
 (! ;; def=Prims.fst(419,66-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_73759c04f27325db967398642c51c66e @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_73759c04f27325db967398642c51c66e @x0 @u1 @x2))
    :qid typing_Tm_abs_73759c04f27325db967398642c51c66e))
  :named typing_Tm_abs_73759c04f27325db967398642c51c66e))
(push) ;; push{1
; universe local constant
(declare-fun uu___76 () Universe)
(declare-fun label_1 () Bool)






; Encoding query formula : forall (a: Type) (wp: Prims.pure_wp a).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     (forall (p: Prims.pure_post a) (q: Prims.pure_post a).
;         (forall (x: a). p x ==> q x) ==> wp p ==> wp q) ==>
;     (forall (p: (_: a -> Prims.prop)) (q: (_: a -> Prims.prop)).
;         (forall (x: a). p x ==> q x) ==> wp (fun x -> p x) ==> wp (fun x -> q x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lift_div_tac_wp’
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
      (and (HasType @x0 (Tm_type uu___76)) (HasType @x1 (Prims.pure_wp uu___76 @x0)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Effect.fsti(133,2-133,27)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Prims.unit)
          ;; def=FStar.Monotonic.Pure.fst(34,2-34,75); use=FStar.Tactics.Effect.fsti(133,2-134,28)
          (forall ((@x3 Term) (@x4 Term))
           (! (implies
             (and
              (HasType @x3 (Prims.pure_post uu___76 @x0))
              (HasType @x4 (Prims.pure_post uu___76 @x0))
              ;; def=FStar.Monotonic.Pure.fst(34,28-34,55); use=FStar.Tactics.Effect.fsti(133,2-134,28)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 @x0)
                  ;; def=FStar.Monotonic.Pure.fst(34,43-34,46); use=FStar.Tactics.Effect.fsti(133,2-134,28)
                  (Valid
                   ;; def=FStar.Monotonic.Pure.fst(34,43-34,46); use=FStar.Tactics.Effect.fsti(133,2-134,28)
                   (ApplyTT @x3 @x5)))
                 ;; def=FStar.Monotonic.Pure.fst(34,51-34,54); use=FStar.Tactics.Effect.fsti(133,2-134,28)
                 (Valid
                  ;; def=FStar.Monotonic.Pure.fst(34,51-34,54); use=FStar.Tactics.Effect.fsti(133,2-134,28)
                  (ApplyTT @x4 @x5)))
                :qid @query.3))
              ;; def=FStar.Monotonic.Pure.fst(34,61-34,65); use=FStar.Tactics.Effect.fsti(133,2-134,28)
              (Valid
               ;; def=FStar.Monotonic.Pure.fst(34,61-34,65); use=FStar.Tactics.Effect.fsti(133,2-134,28)
               (ApplyTT @x1 @x3)))
             ;; def=FStar.Monotonic.Pure.fst(34,70-34,74); use=FStar.Tactics.Effect.fsti(133,2-134,28)
             (Valid
              ;; def=FStar.Monotonic.Pure.fst(34,70-34,74); use=FStar.Tactics.Effect.fsti(133,2-134,28)
              (ApplyTT @x1 @x4)))
            :qid @query.2)))
         ;; def=FStar.Tactics.Effect.fsti(31,2-32,47); use=FStar.Tactics.Effect.fsti(133,2-134,28)
         (forall ((@x3 Term) (@x4 Term))
          (! (implies
            (and
             (HasType @x3 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___76))
             (HasType @x4 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___76))
             ;; def=FStar.Tactics.Effect.fsti(32,4-32,27); use=FStar.Tactics.Effect.fsti(133,2-134,28)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 @x0)
                 ;; def=FStar.Tactics.Effect.fsti(32,15-32,18); use=FStar.Tactics.Effect.fsti(133,2-134,28)
                 (Valid
                  ;; def=FStar.Tactics.Effect.fsti(32,15-32,18); use=FStar.Tactics.Effect.fsti(133,2-134,28)
                  (ApplyTT @x3 @x5)))
                ;; def=FStar.Tactics.Effect.fsti(32,23-32,26); use=FStar.Tactics.Effect.fsti(133,2-134,28)
                (Valid
                 ;; def=FStar.Tactics.Effect.fsti(32,23-32,26); use=FStar.Tactics.Effect.fsti(133,2-134,28)
                 (ApplyTT @x4 @x5)))
               :qid @query.5))
             ;; def=FStar.Tactics.Effect.fsti(134,11-134,28); use=FStar.Tactics.Effect.fsti(134,11-134,28)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(134,11-134,28); use=FStar.Tactics.Effect.fsti(134,11-134,28)
              (ApplyTT @x1 (Tm_abs_73759c04f27325db967398642c51c66e @x0 uu___76 @x3))))
            ;; def=FStar.Tactics.Effect.fsti(134,11-134,28); use=FStar.Tactics.Effect.fsti(134,11-134,28)
            (or
             label_1
             ;; def=FStar.Tactics.Effect.fsti(134,11-134,28); use=FStar.Tactics.Effect.fsti(134,11-134,28)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(134,11-134,28); use=FStar.Tactics.Effect.fsti(134,11-134,28)
              (ApplyTT @x1 (Tm_abs_73759c04f27325db967398642c51c66e @x0 uu___76 @x4)))))
           :qid @query.4)))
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

; QUERY ID: (FStar.Tactics.Effect.lift_div_tac_wp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Non_total_Tm_arrow_c80cc0438aecd1959e3c808a013a0b8b () Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.Effect.with_tactic; Namespace FStar.Tactics.Effect
(assert
 (! (HasType Non_total_Tm_arrow_c80cc0438aecd1959e3c808a013a0b8b (Tm_type U_unknown))
  :named non_total_function_typing_Non_total_Tm_arrow_c80cc0438aecd1959e3c808a013a0b8b))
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (_: Prims.prop) (_: (_: Prims.unit -> FStar.Tactics.Effect.Tac Prims.unit)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     _ /\ (forall (pure_result: Prims.unit). _ ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let assert_by_tactic’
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
       (HasType @x0 Prims.prop)
       (HasType @x1 Non_total_Tm_arrow_c80cc0438aecd1959e3c808a013a0b8b))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Tactics.Effect.fst(35,21-35,22); use=FStar.Tactics.Effect.fst(35,21-35,22)
          (Valid
           ;; def=FStar.Tactics.Effect.fst(35,21-35,22); use=FStar.Tactics.Effect.fst(35,21-35,22)
           @x0)
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Effect.fst(35,27-35,29)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Tactics.Effect.fst(35,21-35,22); use=FStar.Tactics.Effect.fst(35,21-35,22)
              (or
               label_2
               ;; def=FStar.Tactics.Effect.fst(35,21-35,22); use=FStar.Tactics.Effect.fst(35,21-35,22)
               (Valid
                ;; def=FStar.Tactics.Effect.fst(35,21-35,22); use=FStar.Tactics.Effect.fst(35,21-35,22)
                @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Effect.fst(35,27-35,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Effect.fst(35,27-35,29)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Effect.fst(35,27-35,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Effect.fst(35,27-35,29)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.Tactics.Effect.assert_by_tactic, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Non_total_Tm_arrow_b2f0eb284d127d32de5d9bb36a8808c6 (Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.Effect.tac; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(178,16-178,19); use=FStar.Tactics.Effect.fsti(178,22-178,32)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Tactics.Effect.fsti(178,16-178,19); use=FStar.Tactics.Effect.fsti(178,22-178,32)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_b2f0eb284d127d32de5d9bb36a8808c6 @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_b2f0eb284d127d32de5d9bb36a8808c6 @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_b2f0eb284d127d32de5d9bb36a8808c6.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_b2f0eb284d127d32de5d9bb36a8808c6))
  :named non_total_function_typing_Non_total_Tm_arrow_b2f0eb284d127d32de5d9bb36a8808c6))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (_: (_: Prims.unit -> FStar.Tactics.Effect.Tac Prims.unit)) (_: Prims.prop).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     _ /\ (forall (pure_result: Prims.unit). FStar.Tactics.Effect.with_tactic _ _ ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let unfold_with_tactic’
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
       (HasType @x0 Non_total_Tm_arrow_c80cc0438aecd1959e3c808a013a0b8b)
       (HasType @x1 Prims.prop))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Tactics.Effect.fst(49,25-49,26); use=FStar.Tactics.Effect.fst(49,25-49,26)
          (Valid
           ;; def=FStar.Tactics.Effect.fst(49,25-49,26); use=FStar.Tactics.Effect.fst(49,25-49,26)
           @x1)
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Effect.fst(49,29-49,31)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Tactics.Effect.fst(49,25-49,26); use=FStar.Tactics.Effect.fst(49,25-49,26)
              (or
               label_2
               ;; def=FStar.Tactics.Effect.fst(49,25-49,26); use=FStar.Tactics.Effect.fst(49,25-49,26)
               (Valid
                ;; def=FStar.Tactics.Effect.fst(49,25-49,26); use=FStar.Tactics.Effect.fst(49,25-49,26)
                @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Effect.fst(49,29-49,31)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Effect.fst(49,29-49,31)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Effect.fst(49,29-49,31)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Effect.fst(49,29-49,31)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.Tactics.Effect.unfold_with_tactic, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___66 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (_: (_: Prims.unit -> FStar.Tactics.Effect.Tac Prims.unit)) (_: Type) (_: _).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Tactics.Effect.rewrite_with_tactic _ _ == _ ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let unfold_rewrite_with_tactic’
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
       (HasType @x0 Non_total_Tm_arrow_c80cc0438aecd1959e3c808a013a0b8b)
       (HasType @x1 (Tm_type uu___66))
       (HasType @x2 @x1))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Tactics.Effect.fst(51,37-51,39)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Tactics.Effect.fsti(215,10-215,40); use=FStar.Tactics.Effect.fst(51,37-51,39)
              (or
               label_2
               ;; def=FStar.Tactics.Effect.fsti(215,10-215,40); use=FStar.Tactics.Effect.fst(51,37-51,39)
               (= @x2 @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Effect.fst(51,37-51,39)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Effect.fst(51,37-51,39)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Effect.fst(51,37-51,39)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Tactics.Effect.fst(51,37-51,39)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x3 @x4)))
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

; QUERY ID: (FStar.Tactics.Effect.unfold_rewrite_with_tactic, 1)
; STATUS: unsat
