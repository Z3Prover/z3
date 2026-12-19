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
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
; Discriminator definition
(define-fun is-FStar.Order.Eq ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 134) (= __@x0 FStar.Order.Eq)))
; Discriminator definition
(define-fun is-FStar.Order.Gt ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 136) (= __@x0 FStar.Order.Gt)))
; Discriminator definition
(define-fun is-FStar.Order.Lt ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 132) (= __@x0 FStar.Order.Lt)))
; Assumption: FStar.Order.order__uu___haseq
;;; Fact-ids: Name FStar.Order.order__uu___haseq; Namespace FStar.Order
(assert
 (! (Valid (Prims.hasEq U_zero FStar.Order.order)) :named assumption_FStar.Order.order__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= 134 (Term_constr_id FStar.Order.Eq)) :named constructor_distinct_FStar.Order.Eq))
; Constructor distinct
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= 136 (Term_constr_id FStar.Order.Gt)) :named constructor_distinct_FStar.Order.Gt))
; Constructor distinct
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= 132 (Term_constr_id FStar.Order.Lt)) :named constructor_distinct_FStar.Order.Lt))
; Constructor distinct
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= 126 (Term_constr_id FStar.Order.order)) :named constructor_distinct_FStar.Order.order))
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
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (HasType FStar.Order.order (Tm_type U_zero)) :named kinding_FStar.Order.order@tok))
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
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (o: FStar.Order.order). (* - Could not prove post-condition *) Prims.hasEq FStar.Order.order
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ge’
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
      (HasType @x0 FStar.Order.order)
      ;; def=Prims.fst(90,23-90,30); use=FStar.Order.fst(23,11-23,12)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.Order.fst(23,11-23,12)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.Order.fst(23,11-23,12)
        (Prims.hasEq U_zero FStar.Order.order))))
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

; QUERY ID: (FStar.Order.ge, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (o: FStar.Order.order). (* - Could not prove post-condition *) Prims.hasEq FStar.Order.order
; Context: While encoding a query
; While typechecking the top-level declaration ‘let le’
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
      (HasType @x0 FStar.Order.order)
      ;; def=Prims.fst(90,23-90,30); use=FStar.Order.fst(26,11-26,12)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.Order.fst(26,11-26,12)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.Order.fst(26,11-26,12)
        (Prims.hasEq U_zero FStar.Order.order))))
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

; QUERY ID: (FStar.Order.le, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (o: FStar.Order.order). (* - Could not prove post-condition *) Prims.hasEq FStar.Order.order
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ne’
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
      (HasType @x0 FStar.Order.order)
      ;; def=Prims.fst(90,23-90,30); use=FStar.Order.fst(29,11-29,12)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.Order.fst(29,11-29,12)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.Order.fst(29,11-29,12)
        (Prims.hasEq U_zero FStar.Order.order))))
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

; QUERY ID: (FStar.Order.ne, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (o: FStar.Order.order). (* - Could not prove post-condition *) Prims.hasEq FStar.Order.order
; Context: While encoding a query
; While typechecking the top-level declaration ‘let gt’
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
      (HasType @x0 FStar.Order.order)
      ;; def=Prims.fst(90,23-90,30); use=FStar.Order.fst(33,11-33,12)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.Order.fst(33,11-33,12)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.Order.fst(33,11-33,12)
        (Prims.hasEq U_zero FStar.Order.order))))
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

; QUERY ID: (FStar.Order.gt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (o: FStar.Order.order). (* - Could not prove post-condition *) Prims.hasEq FStar.Order.order
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lt’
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
      (HasType @x0 FStar.Order.order)
      ;; def=Prims.fst(90,23-90,30); use=FStar.Order.fst(36,11-36,12)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.Order.fst(36,11-36,12)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.Order.fst(36,11-36,12)
        (Prims.hasEq U_zero FStar.Order.order))))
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

; QUERY ID: (FStar.Order.lt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (o: FStar.Order.order). (* - Could not prove post-condition *) Prims.hasEq FStar.Order.order
; Context: While encoding a query
; While typechecking the top-level declaration ‘let eq’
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
      (HasType @x0 FStar.Order.order)
      ;; def=Prims.fst(90,23-90,30); use=FStar.Order.fst(39,11-39,12)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.Order.fst(39,11-39,12)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.Order.fst(39,11-39,12)
        (Prims.hasEq U_zero FStar.Order.order))))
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

; QUERY ID: (FStar.Order.eq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Order.uu___is_Eq (Term) Term)
(declare-fun FStar.Order.uu___is_Gt (Term) Term)
(declare-fun FStar.Order.uu___is_Lt (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Discriminator equation
;;; Fact-ids: Name FStar.Order.uu___is_Eq; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,20-19,22); use=FStar.Order.fst(19,20-19,22)
  (forall ((@x0 Term))
   (! (= (FStar.Order.uu___is_Eq @x0) (BoxBool (is-FStar.Order.Eq @x0)))
    :pattern ((FStar.Order.uu___is_Eq @x0))
    :qid disc_equation_FStar.Order.Eq))
  :named disc_equation_FStar.Order.Eq))
; Discriminator equation
;;; Fact-ids: Name FStar.Order.uu___is_Gt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,25-19,27); use=FStar.Order.fst(19,25-19,27)
  (forall ((@x0 Term))
   (! (= (FStar.Order.uu___is_Gt @x0) (BoxBool (is-FStar.Order.Gt @x0)))
    :pattern ((FStar.Order.uu___is_Gt @x0))
    :qid disc_equation_FStar.Order.Gt))
  :named disc_equation_FStar.Order.Gt))
; Discriminator equation
;;; Fact-ids: Name FStar.Order.uu___is_Lt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,15-19,17); use=FStar.Order.fst(19,15-19,17)
  (forall ((@x0 Term))
   (! (= (FStar.Order.uu___is_Lt @x0) (BoxBool (is-FStar.Order.Lt @x0)))
    :pattern ((FStar.Order.uu___is_Lt @x0))
    :qid disc_equation_FStar.Order.Lt))
  :named disc_equation_FStar.Order.Lt))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Order.uu___is_Eq; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,20-19,22); use=FStar.Order.fst(19,20-19,22)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 FStar.Order.order) (HasType (FStar.Order.uu___is_Eq @x0) Prims.bool))
    :pattern ((FStar.Order.uu___is_Eq @x0))
    :qid typing_FStar.Order.uu___is_Eq))
  :named typing_FStar.Order.uu___is_Eq))
; free var typing
;;; Fact-ids: Name FStar.Order.uu___is_Gt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,25-19,27); use=FStar.Order.fst(19,25-19,27)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 FStar.Order.order) (HasType (FStar.Order.uu___is_Gt @x0) Prims.bool))
    :pattern ((FStar.Order.uu___is_Gt @x0))
    :qid typing_FStar.Order.uu___is_Gt))
  :named typing_FStar.Order.uu___is_Gt))
; free var typing
;;; Fact-ids: Name FStar.Order.uu___is_Lt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,15-19,17); use=FStar.Order.fst(19,15-19,17)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 FStar.Order.order) (HasType (FStar.Order.uu___is_Lt @x0) Prims.bool))
    :pattern ((FStar.Order.uu___is_Lt @x0))
    :qid typing_FStar.Order.uu___is_Lt))
  :named typing_FStar.Order.uu___is_Lt))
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
(declare-fun label_1 () Bool)
; _: unit -> order
(declare-fun Tm_arrow_d033f7df6f155778bf181d0a4bdfb5f0 () Term)
; kinding_Tm_arrow_d033f7df6f155778bf181d0a4bdfb5f0
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_d033f7df6f155778bf181d0a4bdfb5f0 (Tm_type U_zero))
  :named kinding_Tm_arrow_d033f7df6f155778bf181d0a4bdfb5f0))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(42,20-42,33); use=FStar.Order.fst(43,4-43,7)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_d033f7df6f155778bf181d0a4bdfb5f0)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_d033f7df6f155778bf181d0a4bdfb5f0))
    :qid FStar.Order_pre_typing_Tm_arrow_d033f7df6f155778bf181d0a4bdfb5f0))
  :named FStar.Order_pre_typing_Tm_arrow_d033f7df6f155778bf181d0a4bdfb5f0))
; interpretation_Tm_arrow_d033f7df6f155778bf181d0a4bdfb5f0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(42,20-42,33); use=FStar.Order.fst(43,4-43,7)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_d033f7df6f155778bf181d0a4bdfb5f0)
     (and
      ;; def=FStar.Order.fst(42,20-42,33); use=FStar.Order.fst(43,4-43,7)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) FStar.Order.order))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Order_interpretation_Tm_arrow_d033f7df6f155778bf181d0a4bdfb5f0.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_d033f7df6f155778bf181d0a4bdfb5f0))
    :qid FStar.Order_interpretation_Tm_arrow_d033f7df6f155778bf181d0a4bdfb5f0))
  :named FStar.Order_interpretation_Tm_arrow_d033f7df6f155778bf181d0a4bdfb5f0))
; Encoding query formula : forall (o1: FStar.Order.order) (o2: (_: Prims.unit -> FStar.Order.order)).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post FStar.Order.order).
;     (forall (x: FStar.Order.order). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(Lt? o1) /\ ~(Eq? o1) /\ ~(Gt? o1) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lex’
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
      (and (HasType @x0 FStar.Order.order) (HasType @x1 Tm_arrow_d033f7df6f155778bf181d0a4bdfb5f0))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.Order.order))
          ;; def=Prims.fst(368,29-368,90); use=FStar.Order.fst(44,4-47,14)
          (forall ((@x3 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.Order.fst(44,4-47,14)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.Order.fst(44,4-47,14)
             (ApplyTT @x2 @x3))
            :pattern ((ApplyTT @x2 @x3))
            :qid @query.2))
          ;; def=FStar.Order.fst(43,8-43,10); use=FStar.Order.fst(44,10-44,12)
          (not
           ;; def=FStar.Order.fst(43,8-43,10); use=FStar.Order.fst(44,10-44,12)
           (BoxBool_proj_0 (FStar.Order.uu___is_Lt @x0)))
          ;; def=FStar.Order.fst(43,8-43,10); use=FStar.Order.fst(44,10-44,12)
          (not
           ;; def=FStar.Order.fst(43,8-43,10); use=FStar.Order.fst(44,10-44,12)
           (BoxBool_proj_0 (FStar.Order.uu___is_Eq @x0)))
          ;; def=FStar.Order.fst(43,8-43,10); use=FStar.Order.fst(44,10-44,12)
          (not
           ;; def=FStar.Order.fst(43,8-43,10); use=FStar.Order.fst(44,10-44,12)
           (BoxBool_proj_0 (FStar.Order.uu___is_Gt @x0))))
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

; QUERY ID: (FStar.Order.lex, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.int () Term)
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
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
; free var typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: FStar.Order.order).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post Prims.int).
;     (forall (x: Prims.int). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(Lt? _) /\ ~(Eq? _) /\ ~(Gt? _) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int_of_order’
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
      (HasType @x0 FStar.Order.order)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.int))
          ;; def=Prims.fst(368,29-368,90); use=FStar.Order.fst(56,19-59,13)
          (forall ((@x2 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.Order.fst(56,19-59,13)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.Order.fst(56,19-59,13)
             (ApplyTT @x1 @x2))
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.2))
          ;; def=FStar.Order.fst(56,19-59,13); use=FStar.Order.fst(56,19-59,13)
          (not
           ;; def=FStar.Order.fst(56,19-59,13); use=FStar.Order.fst(56,19-59,13)
           (BoxBool_proj_0 (FStar.Order.uu___is_Lt @x0)))
          ;; def=FStar.Order.fst(56,19-59,13); use=FStar.Order.fst(56,19-59,13)
          (not
           ;; def=FStar.Order.fst(56,19-59,13); use=FStar.Order.fst(56,19-59,13)
           (BoxBool_proj_0 (FStar.Order.uu___is_Eq @x0)))
          ;; def=FStar.Order.fst(56,19-59,13); use=FStar.Order.fst(56,19-59,13)
          (not
           ;; def=FStar.Order.fst(56,19-59,13); use=FStar.Order.fst(56,19-59,13)
           (BoxBool_proj_0 (FStar.Order.uu___is_Gt @x0))))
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

; QUERY ID: (FStar.Order.int_of_order, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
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
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 334 (Term_constr_id (Prims.list @u0 @x1)))
    :pattern ((Prims.list @u0 @x1))
    :qid constructor_distinct_Prims.list))
  :named constructor_distinct_Prims.list))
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
;;; Fact-ids: Name Prims.uu___is_Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Cons @u0 @x1 @x2) (BoxBool (is-Prims.Cons @x2)))
    :pattern ((Prims.uu___is_Cons @u0 @x1 @x2))
    :qid disc_equation_Prims.Cons))
  :named disc_equation_Prims.Cons))
; Discriminator equation
;;; Fact-ids: Name Prims.uu___is_Nil; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Nil @u0 @x1 @x2) (BoxBool (is-Prims.Nil @x2)))
    :pattern ((Prims.uu___is_Nil @u0 @x1 @x2))
    :qid disc_equation_Prims.Nil))
  :named disc_equation_Prims.Nil))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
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
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
; free var typing
;;; Fact-ids: Name Prims.uu___is_Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (Prims.uu___is_Cons @u0 @x1 @x2) Prims.bool))
    :pattern ((Prims.uu___is_Cons @u0 @x1 @x2))
    :qid typing_Prims.uu___is_Cons))
  :named typing_Prims.uu___is_Cons))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___513 () Universe)
; a : Type (Type)
(declare-fun x_748c6d7115954ed01aebf18d90d9ee26_1 () Term)
; binder_x_748c6d7115954ed01aebf18d90d9ee26_1
;;; Fact-ids: 
(assert
 (! (HasType x_748c6d7115954ed01aebf18d90d9ee26_1 (Tm_type uu___513))
  :named binder_x_748c6d7115954ed01aebf18d90d9ee26_1))
; l1 : Prims.list a (Prims.list a)
(declare-fun x_a9618d1d574efc20cc9ed486ca65e9b2_2 () Term)
; binder_x_a9618d1d574efc20cc9ed486ca65e9b2_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_a9618d1d574efc20cc9ed486ca65e9b2_2
   (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1))
  :named binder_x_a9618d1d574efc20cc9ed486ca65e9b2_2))
; l2 : Prims.list a (Prims.list a)
(declare-fun x_a9618d1d574efc20cc9ed486ca65e9b2_3 () Term)
; binder_x_a9618d1d574efc20cc9ed486ca65e9b2_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_a9618d1d574efc20cc9ed486ca65e9b2_3
   (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1))
  :named binder_x_a9618d1d574efc20cc9ed486ca65e9b2_3))
; f : x: a{x << l1} -> y: a{y << l2} -> FStar.Order.order (x: a{x << l1} -> y: a{y << l2} -> FStar.Order.order)
(declare-fun x_8f3ca57451f8c5d1f7ec938e02dac954_4 () Term)
(declare-fun Tm_refine_3239a2e1e2aab5adedc8ffa40a49690b (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(72,6-72,18); use=FStar.Order.fst(72,6-72,18)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_3239a2e1e2aab5adedc8ffa40a49690b @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_3239a2e1e2aab5adedc8ffa40a49690b @u0) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_3239a2e1e2aab5adedc8ffa40a49690b))
  :named refinement_kinding_Tm_refine_3239a2e1e2aab5adedc8ffa40a49690b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(72,6-72,18); use=FStar.Order.fst(72,6-72,18)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3239a2e1e2aab5adedc8ffa40a49690b @u2))
     (and
      (HasTypeFuel @u0 @x1 x_748c6d7115954ed01aebf18d90d9ee26_1)
      ;; def=FStar.Order.fst(72,10-72,17); use=FStar.Order.fst(72,10-72,17)
      (Valid
       ;; def=FStar.Order.fst(72,10-72,17); use=FStar.Order.fst(72,10-72,17)
       (Prims.precedes
        @u2
        @u2
        x_748c6d7115954ed01aebf18d90d9ee26_1
        (Prims.list @u2 x_748c6d7115954ed01aebf18d90d9ee26_1)
        @x1
        x_a9618d1d574efc20cc9ed486ca65e9b2_2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3239a2e1e2aab5adedc8ffa40a49690b @u2)))
    :qid refinement_interpretation_Tm_refine_3239a2e1e2aab5adedc8ffa40a49690b))
  :named refinement_interpretation_Tm_refine_3239a2e1e2aab5adedc8ffa40a49690b))
; haseq for Tm_refine_3239a2e1e2aab5adedc8ffa40a49690b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(72,6-72,18); use=FStar.Order.fst(72,6-72,18)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_3239a2e1e2aab5adedc8ffa40a49690b @u0)))
     (Valid (Prims.hasEq @u0 x_748c6d7115954ed01aebf18d90d9ee26_1)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_3239a2e1e2aab5adedc8ffa40a49690b @u0))))
    :qid haseqTm_refine_3239a2e1e2aab5adedc8ffa40a49690b))
  :named haseqTm_refine_3239a2e1e2aab5adedc8ffa40a49690b))
(declare-fun Tm_refine_9265a34fe454c7f68b01fa43e00da130 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(72,22-72,34); use=FStar.Order.fst(72,22-72,34)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_9265a34fe454c7f68b01fa43e00da130 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_9265a34fe454c7f68b01fa43e00da130 @u0) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_9265a34fe454c7f68b01fa43e00da130))
  :named refinement_kinding_Tm_refine_9265a34fe454c7f68b01fa43e00da130))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(72,22-72,34); use=FStar.Order.fst(72,22-72,34)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9265a34fe454c7f68b01fa43e00da130 @u2))
     (and
      (HasTypeFuel @u0 @x1 x_748c6d7115954ed01aebf18d90d9ee26_1)
      ;; def=FStar.Order.fst(72,26-72,33); use=FStar.Order.fst(72,26-72,33)
      (Valid
       ;; def=FStar.Order.fst(72,26-72,33); use=FStar.Order.fst(72,26-72,33)
       (Prims.precedes
        @u2
        @u2
        x_748c6d7115954ed01aebf18d90d9ee26_1
        (Prims.list @u2 x_748c6d7115954ed01aebf18d90d9ee26_1)
        @x1
        x_a9618d1d574efc20cc9ed486ca65e9b2_3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9265a34fe454c7f68b01fa43e00da130 @u2)))
    :qid refinement_interpretation_Tm_refine_9265a34fe454c7f68b01fa43e00da130))
  :named refinement_interpretation_Tm_refine_9265a34fe454c7f68b01fa43e00da130))
; haseq for Tm_refine_9265a34fe454c7f68b01fa43e00da130
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(72,22-72,34); use=FStar.Order.fst(72,22-72,34)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_9265a34fe454c7f68b01fa43e00da130 @u0)))
     (Valid (Prims.hasEq @u0 x_748c6d7115954ed01aebf18d90d9ee26_1)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_9265a34fe454c7f68b01fa43e00da130 @u0))))
    :qid haseqTm_refine_9265a34fe454c7f68b01fa43e00da130))
  :named haseqTm_refine_9265a34fe454c7f68b01fa43e00da130))
; x: a{x << l1} -> y: a{y << l2} -> order
(declare-fun Tm_arrow_be799e95647fd16d4abd67375ba82659 (Universe) Term)
; kinding_Tm_arrow_be799e95647fd16d4abd67375ba82659
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(72,6-72,43); use=FStar.Order.fst(72,6-72,43)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_be799e95647fd16d4abd67375ba82659 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_be799e95647fd16d4abd67375ba82659 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_be799e95647fd16d4abd67375ba82659))
  :named kinding_Tm_arrow_be799e95647fd16d4abd67375ba82659))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(72,6-72,43); use=FStar.Order.fst(72,6-72,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_be799e95647fd16d4abd67375ba82659 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_be799e95647fd16d4abd67375ba82659 @u2)))
    :qid FStar.Order_pre_typing_Tm_arrow_be799e95647fd16d4abd67375ba82659))
  :named FStar.Order_pre_typing_Tm_arrow_be799e95647fd16d4abd67375ba82659))
; interpretation_Tm_arrow_be799e95647fd16d4abd67375ba82659
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(72,6-72,43); use=FStar.Order.fst(72,6-72,43)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_be799e95647fd16d4abd67375ba82659 @u1))
     (and
      ;; def=FStar.Order.fst(72,6-72,43); use=FStar.Order.fst(72,6-72,43)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_refine_3239a2e1e2aab5adedc8ffa40a49690b @u1))
          (HasType @x3 (Tm_refine_9265a34fe454c7f68b01fa43e00da130 @u1)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) FStar.Order.order))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Order_interpretation_Tm_arrow_be799e95647fd16d4abd67375ba82659.1))
      (IsTotFun @x0)
      ;; def=FStar.Order.fst(72,6-72,43); use=FStar.Order.fst(72,6-72,43)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_3239a2e1e2aab5adedc8ffa40a49690b @u1))
         (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Order_interpretation_Tm_arrow_be799e95647fd16d4abd67375ba82659.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_be799e95647fd16d4abd67375ba82659 @u1)))
    :qid FStar.Order_interpretation_Tm_arrow_be799e95647fd16d4abd67375ba82659))
  :named FStar.Order_interpretation_Tm_arrow_be799e95647fd16d4abd67375ba82659))
; binder_x_8f3ca57451f8c5d1f7ec938e02dac954_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_8f3ca57451f8c5d1f7ec938e02dac954_4
   (Tm_arrow_be799e95647fd16d4abd67375ba82659 uu___513))
  :named binder_x_8f3ca57451f8c5d1f7ec938e02dac954_4))
(declare-fun Tm_refine_556b4cb22878ea0327548dbe495c44ac (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(72,6-72,18); use=FStar.Order.fst(72,6-72,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_556b4cb22878ea0327548dbe495c44ac))
  :named refinement_kinding_Tm_refine_556b4cb22878ea0327548dbe495c44ac))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(72,6-72,18); use=FStar.Order.fst(72,6-72,18)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.Order.fst(72,10-72,17); use=FStar.Order.fst(72,10-72,17)
      (Valid
       ;; def=FStar.Order.fst(72,10-72,17); use=FStar.Order.fst(72,10-72,17)
       (Prims.precedes @u2 @u2 @x3 (Prims.list @u2 @x3) @x1 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_556b4cb22878ea0327548dbe495c44ac))
  :named refinement_interpretation_Tm_refine_556b4cb22878ea0327548dbe495c44ac))
; haseq for Tm_refine_556b4cb22878ea0327548dbe495c44ac
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(72,6-72,18); use=FStar.Order.fst(72,6-72,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u0 @x1 @x2))))
    :qid haseqTm_refine_556b4cb22878ea0327548dbe495c44ac))
  :named haseqTm_refine_556b4cb22878ea0327548dbe495c44ac))

; x: a{x << l1} -> y: a{y << l2} -> order
(declare-fun Tm_arrow_5dfca6dd061308438c9698e72afa076d (Universe Term Term Term) Term)
; kinding_Tm_arrow_5dfca6dd061308438c9698e72afa076d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(72,6-72,43); use=FStar.Order.fst(72,6-72,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_5dfca6dd061308438c9698e72afa076d @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_5dfca6dd061308438c9698e72afa076d @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid kinding_Tm_arrow_5dfca6dd061308438c9698e72afa076d))
  :named kinding_Tm_arrow_5dfca6dd061308438c9698e72afa076d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(72,6-72,43); use=FStar.Order.fst(72,6-72,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_5dfca6dd061308438c9698e72afa076d @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_5dfca6dd061308438c9698e72afa076d @u2 @x3 @x4 @x5)))
    :qid FStar.Order_pre_typing_Tm_arrow_5dfca6dd061308438c9698e72afa076d))
  :named FStar.Order_pre_typing_Tm_arrow_5dfca6dd061308438c9698e72afa076d))
; interpretation_Tm_arrow_5dfca6dd061308438c9698e72afa076d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(72,6-72,43); use=FStar.Order.fst(72,6-72,43)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5dfca6dd061308438c9698e72afa076d @u1 @x2 @x3 @x4))
     (and
      ;; def=FStar.Order.fst(72,6-72,43); use=FStar.Order.fst(72,6-72,43)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u1 @x2 @x3))
          (HasType @x6 (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u1 @x2 @x4)))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) FStar.Order.order))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.Order_interpretation_Tm_arrow_5dfca6dd061308438c9698e72afa076d.1))
      (IsTotFun @x0)
      ;; def=FStar.Order.fst(72,6-72,43); use=FStar.Order.fst(72,6-72,43)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u1 @x2 @x3))
         (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Order_interpretation_Tm_arrow_5dfca6dd061308438c9698e72afa076d.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5dfca6dd061308438c9698e72afa076d @u1 @x2 @x3 @x4)))
    :qid FStar.Order_interpretation_Tm_arrow_5dfca6dd061308438c9698e72afa076d))
  :named FStar.Order_interpretation_Tm_arrow_5dfca6dd061308438c9698e72afa076d))
(declare-fun Tm_refine_0efc0480dfbc89e46a8e0a5bff1f7dce (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(71,3-78,65); use=FStar.Order.fst(71,3-78,65)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0efc0480dfbc89e46a8e0a5bff1f7dce @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0efc0480dfbc89e46a8e0a5bff1f7dce @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0efc0480dfbc89e46a8e0a5bff1f7dce))
  :named refinement_kinding_Tm_refine_0efc0480dfbc89e46a8e0a5bff1f7dce))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(71,3-78,65); use=FStar.Order.fst(71,3-78,65)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0efc0480dfbc89e46a8e0a5bff1f7dce @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_5dfca6dd061308438c9698e72afa076d @u2 @x3 @x4 @x5))
      ;; def=FStar.Order.fst(71,3-78,65); use=FStar.Order.fst(71,3-78,65)
      ;; def=FStar.Order.fst(71,3-78,65); use=FStar.Order.fst(71,3-78,65)
      (or
       ;; def=FStar.Order.fst(74,4-78,65); use=FStar.Order.fst(74,4-78,65)
       (Valid
        ;; def=FStar.Order.fst(74,4-78,65); use=FStar.Order.fst(74,4-78,65)
        (Prims.precedes
         @u2
         @u2
         (Prims.list @u2 @x3)
         (Prims.list @u2 x_748c6d7115954ed01aebf18d90d9ee26_1)
         @x4
         x_a9618d1d574efc20cc9ed486ca65e9b2_2))
       ;; def=FStar.Order.fst(71,3-78,65); use=FStar.Order.fst(71,3-78,65)
       (and
        ;; def=FStar.Order.fst(71,3-71,5); use=FStar.Order.fst(71,3-71,5)
        (Valid
         ;; def=FStar.Order.fst(71,3-71,5); use=FStar.Order.fst(71,3-71,5)
         (Prims.op_Equals_Equals_Equals
          @u2
          (Prims.list @u2 @x3)
          (Prims.list @u2 x_748c6d7115954ed01aebf18d90d9ee26_1)
          @x4
          x_a9618d1d574efc20cc9ed486ca65e9b2_2))
        ;; def=FStar.Order.fst(74,4-78,65); use=FStar.Order.fst(74,4-78,65)
        (Valid
         ;; def=FStar.Order.fst(74,4-78,65); use=FStar.Order.fst(74,4-78,65)
         (Prims.precedes
          @u2
          @u2
          (Prims.list @u2 @x3)
          (Prims.list @u2 x_748c6d7115954ed01aebf18d90d9ee26_1)
          @x5
          x_a9618d1d574efc20cc9ed486ca65e9b2_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0efc0480dfbc89e46a8e0a5bff1f7dce @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0efc0480dfbc89e46a8e0a5bff1f7dce))
  :named refinement_interpretation_Tm_refine_0efc0480dfbc89e46a8e0a5bff1f7dce))
; haseq for Tm_refine_0efc0480dfbc89e46a8e0a5bff1f7dce
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(71,3-78,65); use=FStar.Order.fst(71,3-78,65)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0efc0480dfbc89e46a8e0a5bff1f7dce @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_5dfca6dd061308438c9698e72afa076d @u0 @x1 @x2 @x3))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_0efc0480dfbc89e46a8e0a5bff1f7dce @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0efc0480dfbc89e46a8e0a5bff1f7dce))
  :named haseqTm_refine_0efc0480dfbc89e46a8e0a5bff1f7dce))
(declare-fun FStar.Order.compare_list (Universe Term Term Term Term) Term)




; l1: list a ->     l2: list a ->     f: (x: a{x << l1} -> y: a{y << l2} -> order){l1 << l1 \/ l1 === l1 /\ l2 << l2}   -> order
(declare-fun Tm_arrow_e00246f9eeaa7ca8c3ef2e8c5bde8503 (Universe) Term)
; kinding_Tm_arrow_e00246f9eeaa7ca8c3ef2e8c5bde8503
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(70,25-78,65); use=FStar.Order.fst(70,25-78,65)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_e00246f9eeaa7ca8c3ef2e8c5bde8503 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_e00246f9eeaa7ca8c3ef2e8c5bde8503 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_e00246f9eeaa7ca8c3ef2e8c5bde8503))
  :named kinding_Tm_arrow_e00246f9eeaa7ca8c3ef2e8c5bde8503))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(70,25-78,65); use=FStar.Order.fst(70,25-78,65)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e00246f9eeaa7ca8c3ef2e8c5bde8503 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e00246f9eeaa7ca8c3ef2e8c5bde8503 @u2)))
    :qid FStar.Order_pre_typing_Tm_arrow_e00246f9eeaa7ca8c3ef2e8c5bde8503))
  :named FStar.Order_pre_typing_Tm_arrow_e00246f9eeaa7ca8c3ef2e8c5bde8503))
; interpretation_Tm_arrow_e00246f9eeaa7ca8c3ef2e8c5bde8503
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(70,25-78,65); use=FStar.Order.fst(70,25-78,65)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e00246f9eeaa7ca8c3ef2e8c5bde8503 @u1))
     (and
      ;; def=FStar.Order.fst(70,25-78,65); use=FStar.Order.fst(70,25-78,65)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Prims.list @u1 @x2))
          (HasType @x4 (Prims.list @u1 @x2))
          (HasType @x5 (Tm_refine_0efc0480dfbc89e46a8e0a5bff1f7dce @u1 @x2 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) FStar.Order.order))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.Order_interpretation_Tm_arrow_e00246f9eeaa7ca8c3ef2e8c5bde8503.1))
      (IsTotFun @x0)
      ;; def=FStar.Order.fst(70,25-78,65); use=FStar.Order.fst(70,25-78,65)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Order_interpretation_Tm_arrow_e00246f9eeaa7ca8c3ef2e8c5bde8503.2))
      ;; def=FStar.Order.fst(70,25-78,65); use=FStar.Order.fst(70,25-78,65)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Order_interpretation_Tm_arrow_e00246f9eeaa7ca8c3ef2e8c5bde8503.3))
      ;; def=FStar.Order.fst(70,25-78,65); use=FStar.Order.fst(70,25-78,65)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Prims.list @u1 @x2))
          (HasType @x4 (Prims.list @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Order_interpretation_Tm_arrow_e00246f9eeaa7ca8c3ef2e8c5bde8503.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e00246f9eeaa7ca8c3ef2e8c5bde8503 @u1)))
    :qid FStar.Order_interpretation_Tm_arrow_e00246f9eeaa7ca8c3ef2e8c5bde8503))
  :named FStar.Order_interpretation_Tm_arrow_e00246f9eeaa7ca8c3ef2e8c5bde8503))
(declare-fun FStar.Order.compare_list@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(70,8-70,20); use=FStar.Order.fst(70,8-70,20)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Order.fst(70,8-70,20); use=FStar.Order.fst(70,8-70,20)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Order.compare_list@tok @u0) @x1) @x2) @x3) @x4)
       (FStar.Order.compare_list @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Order.compare_list@tok @u0) @x1) @x2) @x3) @x4))
      :pattern ((FStar.Order.compare_list @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Order.compare_list.1))
    :pattern ((FStar.Order.compare_list@tok @u0))
    :qid token_correspondence_FStar.Order.compare_list))
  :named token_correspondence_FStar.Order.compare_list))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(70,8-70,20); use=FStar.Order.fst(70,8-70,20)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Order.compare_list@tok @u0) (Tm_arrow_e00246f9eeaa7ca8c3ef2e8c5bde8503 @u0))
    :pattern ((FStar.Order.compare_list@tok @u0))
    :qid function_token_typing_FStar.Order.compare_list))
  :named function_token_typing_FStar.Order.compare_list))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(70,8-70,20); use=FStar.Order.fst(70,8-70,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1))
      (HasType @x4 (Tm_refine_0efc0480dfbc89e46a8e0a5bff1f7dce @u0 @x1 @x2 @x3)))
     (HasType (FStar.Order.compare_list @u0 @x1 @x2 @x3 @x4) FStar.Order.order))
    :pattern ((FStar.Order.compare_list @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Order.compare_list))
  :named typing_FStar.Order.compare_list))
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (k: Prims.pure_post FStar.Order.order).
;   (forall (x: FStar.Order.order). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? (l1, l2)._1 && Nil? (l1, l2)._2) /\ ~(Nil? (l1, l2)._1) /\ ~(Nil? (l1, l2)._2) /\
;     ~(Cons? (l1, l2)._1 && Cons? (l1, l2)._2) ==>
;     Prims.l_False) /\
;   (~(Nil? (l1, l2)._1 && Nil? (l1, l2)._2) ==>
;     ~(Nil? (l1, l2)._1) ==>
;     ~(Nil? (l1, l2)._2) ==>
;     (forall (b: a) (b: Prims.list a) (b: a) (b: Prims.list a).
;         (l1, l2) == (b :: b, b :: b) ==>
;         b << l1 /\
;         (forall (any_result: a).
;             b == any_result ==>
;             b << l2 /\
;             (forall (any_result: a).
;                 b == any_result ==>
;                 (forall (any_result: FStar.Order.order).
;                     f b b == any_result ==>
;                     (forall (_: Prims.unit).
;                         (* - Could not prove post-condition *)
;                         (forall (x: a). x << b ==> x << l1) /\
;                         (forall (x: a{x << l1}) (y: a). y << b ==> y << l2) /\
;                         (b << l1 \/ b === l1 /\ b << l2)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec compare_list’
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
       ;; def=Prims.fst(368,29-368,90); use=FStar.Order.fst(74,4-78,65)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.Order.fst(74,4-78,65)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.Order.fst(74,4-78,65)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Order.fst(74,4-78,65)
      (and
       (implies
        ;; def=FStar.Order.fst(75,6-78,18); use=FStar.Order.fst(75,6-78,18)
        (and
         ;; def=FStar.Order.fst(75,6-75,12); use=FStar.Order.fst(75,6-75,12)
         (not
          ;; def=FStar.Order.fst(75,6-75,12); use=FStar.Order.fst(75,6-75,12)
          (and
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             uu___513
             x_748c6d7115954ed01aebf18d90d9ee26_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              uu___513
              uu___513
              (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
              (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___513
               uu___513
               (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
               (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
               x_a9618d1d574efc20cc9ed486ca65e9b2_2
               x_a9618d1d574efc20cc9ed486ca65e9b2_3))))
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             uu___513
             x_748c6d7115954ed01aebf18d90d9ee26_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              uu___513
              uu___513
              (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
              (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___513
               uu___513
               (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
               (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
               x_a9618d1d574efc20cc9ed486ca65e9b2_2
               x_a9618d1d574efc20cc9ed486ca65e9b2_3))))))
         ;; def=FStar.Order.fst(76,6-76,11); use=FStar.Order.fst(76,6-76,11)
         (not
          ;; def=FStar.Order.fst(76,6-76,11); use=FStar.Order.fst(76,6-76,11)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___513
            x_748c6d7115954ed01aebf18d90d9ee26_1
            (FStar.Pervasives.Native.__proj__Mktuple2__item___1
             uu___513
             uu___513
             (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
             (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
             (FStar.Pervasives.Native.Mktuple2
              uu___513
              uu___513
              (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
              (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
              x_a9618d1d574efc20cc9ed486ca65e9b2_2
              x_a9618d1d574efc20cc9ed486ca65e9b2_3)))))
         ;; def=FStar.Order.fst(77,6-77,11); use=FStar.Order.fst(77,6-77,11)
         (not
          ;; def=FStar.Order.fst(77,6-77,11); use=FStar.Order.fst(77,6-77,11)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___513
            x_748c6d7115954ed01aebf18d90d9ee26_1
            (FStar.Pervasives.Native.__proj__Mktuple2__item___2
             uu___513
             uu___513
             (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
             (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
             (FStar.Pervasives.Native.Mktuple2
              uu___513
              uu___513
              (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
              (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
              x_a9618d1d574efc20cc9ed486ca65e9b2_2
              x_a9618d1d574efc20cc9ed486ca65e9b2_3)))))
         ;; def=FStar.Order.fst(78,6-78,18); use=FStar.Order.fst(78,6-78,18)
         (not
          ;; def=FStar.Order.fst(78,6-78,18); use=FStar.Order.fst(78,6-78,18)
          (and
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             uu___513
             x_748c6d7115954ed01aebf18d90d9ee26_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              uu___513
              uu___513
              (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
              (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___513
               uu___513
               (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
               (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
               x_a9618d1d574efc20cc9ed486ca65e9b2_2
               x_a9618d1d574efc20cc9ed486ca65e9b2_3))))
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             uu___513
             x_748c6d7115954ed01aebf18d90d9ee26_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              uu___513
              uu___513
              (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
              (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___513
               uu___513
               (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
               (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
               x_a9618d1d574efc20cc9ed486ca65e9b2_2
               x_a9618d1d574efc20cc9ed486ca65e9b2_3)))))))
        label_1)
       (implies
        ;; def=Prims.fst(355,18-355,39); use=FStar.Order.fst(74,4-78,65)
        (and
         ;; def=Prims.fst(355,19-355,21); use=FStar.Order.fst(74,4-78,65)
         (not
          ;; def=FStar.Order.fst(75,6-75,12); use=FStar.Order.fst(75,6-75,12)
          (and
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             uu___513
             x_748c6d7115954ed01aebf18d90d9ee26_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              uu___513
              uu___513
              (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
              (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___513
               uu___513
               (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
               (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
               x_a9618d1d574efc20cc9ed486ca65e9b2_2
               x_a9618d1d574efc20cc9ed486ca65e9b2_3))))
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             uu___513
             x_748c6d7115954ed01aebf18d90d9ee26_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              uu___513
              uu___513
              (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
              (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___513
               uu___513
               (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
               (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
               x_a9618d1d574efc20cc9ed486ca65e9b2_2
               x_a9618d1d574efc20cc9ed486ca65e9b2_3))))))
         ;; def=Prims.fst(355,19-355,21); use=FStar.Order.fst(74,4-78,65)
         (not
          ;; def=FStar.Order.fst(76,6-76,11); use=FStar.Order.fst(76,6-76,11)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___513
            x_748c6d7115954ed01aebf18d90d9ee26_1
            (FStar.Pervasives.Native.__proj__Mktuple2__item___1
             uu___513
             uu___513
             (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
             (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
             (FStar.Pervasives.Native.Mktuple2
              uu___513
              uu___513
              (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
              (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
              x_a9618d1d574efc20cc9ed486ca65e9b2_2
              x_a9618d1d574efc20cc9ed486ca65e9b2_3)))))
         ;; def=Prims.fst(355,19-355,21); use=FStar.Order.fst(74,4-78,65)
         (not
          ;; def=FStar.Order.fst(77,6-77,11); use=FStar.Order.fst(77,6-77,11)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___513
            x_748c6d7115954ed01aebf18d90d9ee26_1
            (FStar.Pervasives.Native.__proj__Mktuple2__item___2
             uu___513
             uu___513
             (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
             (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
             (FStar.Pervasives.Native.Mktuple2
              uu___513
              uu___513
              (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
              (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
              x_a9618d1d574efc20cc9ed486ca65e9b2_2
              x_a9618d1d574efc20cc9ed486ca65e9b2_3))))))
        ;; def=Prims.fst(381,28-381,49); use=FStar.Order.fst(74,4-78,65)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_748c6d7115954ed01aebf18d90d9ee26_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.Order.fst(74,4-78,65)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1))
              ;; def=Prims.fst(381,28-381,49); use=FStar.Order.fst(74,4-78,65)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_748c6d7115954ed01aebf18d90d9ee26_1)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.Order.fst(74,4-78,65)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1))
                     ;; def=FStar.Order.fst(74,10-78,18); use=FStar.Order.fst(74,10-78,18)
                     (=
                      (FStar.Pervasives.Native.Mktuple2
                       uu___513
                       uu___513
                       (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
                       (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
                       x_a9618d1d574efc20cc9ed486ca65e9b2_2
                       x_a9618d1d574efc20cc9ed486ca65e9b2_3)
                      (FStar.Pervasives.Native.Mktuple2
                       uu___513
                       uu___513
                       (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
                       (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
                       (Prims.Cons uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1 @x1 @x2)
                       (Prims.Cons uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1 @x3 @x4))))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Order.fst(74,4-78,65)
                    (and
                     ;; def=FStar.Order.fst(72,10-72,17); use=FStar.Order.fst(78,29-78,30)
                     (or
                      label_2
                      ;; def=FStar.Order.fst(72,10-72,17); use=FStar.Order.fst(78,29-78,30)
                      (Valid
                       ;; def=FStar.Order.fst(72,10-72,17); use=FStar.Order.fst(78,29-78,30)
                       (Prims.precedes
                        uu___513
                        uu___513
                        x_748c6d7115954ed01aebf18d90d9ee26_1
                        (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
                        @x1
                        x_a9618d1d574efc20cc9ed486ca65e9b2_2)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Order.fst(74,4-78,65)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 x_748c6d7115954ed01aebf18d90d9ee26_1)
                         ;; def=FStar.Order.fst(72,6-78,7); use=FStar.Order.fst(74,4-78,65)
                         (= @x1 @x5))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.Order.fst(74,4-78,65)
                        (and
                         ;; def=FStar.Order.fst(72,26-72,33); use=FStar.Order.fst(78,31-78,32)
                         (or
                          label_3
                          ;; def=FStar.Order.fst(72,26-72,33); use=FStar.Order.fst(78,31-78,32)
                          (Valid
                           ;; def=FStar.Order.fst(72,26-72,33); use=FStar.Order.fst(78,31-78,32)
                           (Prims.precedes
                            uu___513
                            uu___513
                            x_748c6d7115954ed01aebf18d90d9ee26_1
                            (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
                            @x3
                            x_a9618d1d574efc20cc9ed486ca65e9b2_3)))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Order.fst(74,4-78,65)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 x_748c6d7115954ed01aebf18d90d9ee26_1)
                             ;; def=FStar.Order.fst(72,22-78,14); use=FStar.Order.fst(74,4-78,65)
                             (= @x3 @x6))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Order.fst(74,4-78,65)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 FStar.Order.order)
                                ;; def=FStar.Order.fst(74,4-78,65); use=FStar.Order.fst(74,4-78,65)
                                (=
                                 (ApplyTT (ApplyTT x_8f3ca57451f8c5d1f7ec938e02dac954_4 @x1) @x3)
                                 @x7))
                               ;; def=FStar.Order.fst(74,4-78,65); use=FStar.Order.fst(74,4-78,65)
                               (forall ((@x8 Term))
                                (! (implies
                                  (HasType @x8 Prims.unit)
                                  ;; def=FStar.Order.fst(71,3-78,65); use=FStar.Order.fst(78,63-78,64)
                                  (and
                                   ;; def=FStar.Order.fst(78,63-78,64); use=FStar.Order.fst(78,63-78,64)
                                   (forall ((@x9 Term))
                                    (! (implies
                                      (and
                                       (HasType @x9 x_748c6d7115954ed01aebf18d90d9ee26_1)
                                       ;; def=FStar.Order.fst(72,10-72,17); use=FStar.Order.fst(78,63-78,64)
                                       (Valid
                                        ;; def=FStar.Order.fst(72,10-72,17); use=FStar.Order.fst(78,63-78,64)
                                        (Prims.precedes
                                         uu___513
                                         uu___513
                                         x_748c6d7115954ed01aebf18d90d9ee26_1
                                         (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
                                         @x9
                                         @x2)))
                                      ;; def=FStar.Order.fst(72,10-72,17); use=FStar.Order.fst(78,63-78,64)
                                      (or
                                       label_4
                                       ;; def=FStar.Order.fst(72,10-72,17); use=FStar.Order.fst(78,63-78,64)
                                       (Valid
                                        ;; def=FStar.Order.fst(72,10-72,17); use=FStar.Order.fst(78,63-78,64)
                                        (Prims.precedes
                                         uu___513
                                         uu___513
                                         x_748c6d7115954ed01aebf18d90d9ee26_1
                                         (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
                                         @x9
                                         x_a9618d1d574efc20cc9ed486ca65e9b2_2))))
                                     :qid @query.10))
                                   ;; def=FStar.Order.fst(78,63-78,64); use=FStar.Order.fst(78,63-78,64)
                                   (forall ((@x9 Term) (@x10 Term))
                                    (! (implies
                                      (and
                                       (HasType
                                        @x9
                                        (Tm_refine_3239a2e1e2aab5adedc8ffa40a49690b uu___513))
                                       (HasType @x10 x_748c6d7115954ed01aebf18d90d9ee26_1)
                                       ;; def=FStar.Order.fst(72,26-72,33); use=FStar.Order.fst(78,63-78,64)
                                       (Valid
                                        ;; def=FStar.Order.fst(72,26-72,33); use=FStar.Order.fst(78,63-78,64)
                                        (Prims.precedes
                                         uu___513
                                         uu___513
                                         x_748c6d7115954ed01aebf18d90d9ee26_1
                                         (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
                                         @x10
                                         @x4)))
                                      ;; def=FStar.Order.fst(72,26-72,33); use=FStar.Order.fst(78,63-78,64)
                                      (or
                                       label_5
                                       ;; def=FStar.Order.fst(72,26-72,33); use=FStar.Order.fst(78,63-78,64)
                                       (Valid
                                        ;; def=FStar.Order.fst(72,26-72,33); use=FStar.Order.fst(78,63-78,64)
                                        (Prims.precedes
                                         uu___513
                                         uu___513
                                         x_748c6d7115954ed01aebf18d90d9ee26_1
                                         (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
                                         @x10
                                         x_a9618d1d574efc20cc9ed486ca65e9b2_3))))
                                     :qid @query.11))
                                   ;; def=FStar.Order.fst(71,3-78,65); use=FStar.Order.fst(78,63-78,64)
                                   (or
                                    label_6
                                    ;; def=FStar.Order.fst(74,4-78,65); use=FStar.Order.fst(78,63-78,64)
                                    (Valid
                                     ;; def=FStar.Order.fst(74,4-78,65); use=FStar.Order.fst(78,63-78,64)
                                     (Prims.precedes
                                      uu___513
                                      uu___513
                                      (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
                                      (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
                                      @x2
                                      x_a9618d1d574efc20cc9ed486ca65e9b2_2))
                                    ;; def=FStar.Order.fst(71,3-78,65); use=FStar.Order.fst(78,63-78,64)
                                    (and
                                     ;; def=FStar.Order.fst(71,3-71,5); use=FStar.Order.fst(78,63-78,64)
                                     (Valid
                                      ;; def=FStar.Order.fst(71,3-71,5); use=FStar.Order.fst(78,63-78,64)
                                      (Prims.op_Equals_Equals_Equals
                                       uu___513
                                       (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
                                       (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
                                       @x2
                                       x_a9618d1d574efc20cc9ed486ca65e9b2_2))
                                     ;; def=FStar.Order.fst(74,4-78,65); use=FStar.Order.fst(78,63-78,64)
                                     (Valid
                                      ;; def=FStar.Order.fst(74,4-78,65); use=FStar.Order.fst(78,63-78,64)
                                      (Prims.precedes
                                       uu___513
                                       uu___513
                                       (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
                                       (Prims.list uu___513 x_748c6d7115954ed01aebf18d90d9ee26_1)
                                       @x4
                                       x_a9618d1d574efc20cc9ed486ca65e9b2_3))))))
                                 :qid @query.9)))
                              :qid @query.8)))
                           :qid @query.7))))
                       :qid @query.6))))
                   :qid @query.5)))
                :qid @query.4)))
             :qid @query.3)))
          :qid @query.2)))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Order.compare_list, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(push) ;; push{1
; universe local constant
(declare-fun uu___25 () Universe)
(declare-fun label_1 () Bool)
; _: 'a -> _: 'a -> order
(declare-fun Tm_arrow_27cc418849843b85d0602c792e95b965 (Term Universe) Term)
; kinding_Tm_arrow_27cc418849843b85d0602c792e95b965
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(80,34-81,20); use=FStar.Order.fst(81,4-81,20)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_27cc418849843b85d0602c792e95b965 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_27cc418849843b85d0602c792e95b965 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_27cc418849843b85d0602c792e95b965))
  :named kinding_Tm_arrow_27cc418849843b85d0602c792e95b965))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(80,34-81,20); use=FStar.Order.fst(81,4-81,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_27cc418849843b85d0602c792e95b965 @x2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_27cc418849843b85d0602c792e95b965 @x2 @u3)))
    :qid FStar.Order_pre_typing_Tm_arrow_27cc418849843b85d0602c792e95b965))
  :named FStar.Order_pre_typing_Tm_arrow_27cc418849843b85d0602c792e95b965))
; interpretation_Tm_arrow_27cc418849843b85d0602c792e95b965
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Order.fst(80,34-81,20); use=FStar.Order.fst(81,4-81,20)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_27cc418849843b85d0602c792e95b965 @x1 @u2))
     (and
      ;; def=FStar.Order.fst(80,34-81,20); use=FStar.Order.fst(81,4-81,20)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) FStar.Order.order))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Order_interpretation_Tm_arrow_27cc418849843b85d0602c792e95b965.1))
      (IsTotFun @x0)
      ;; def=FStar.Order.fst(80,34-81,20); use=FStar.Order.fst(81,4-81,20)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Order_interpretation_Tm_arrow_27cc418849843b85d0602c792e95b965.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_27cc418849843b85d0602c792e95b965 @x1 @u2)))
    :qid FStar.Order_interpretation_Tm_arrow_27cc418849843b85d0602c792e95b965))
  :named FStar.Order_interpretation_Tm_arrow_27cc418849843b85d0602c792e95b965))
; Encoding query formula : forall ('a: Type)
;   (f: (_: 'a -> _: 'a -> FStar.Order.order))
;   (x: FStar.Pervasives.Native.option 'a)
;   (y: FStar.Pervasives.Native.option 'a).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post FStar.Order.order).
;     (forall (x: FStar.Order.order). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(None? (x, y)._1 && None? (x, y)._2) /\ ~(None? (x, y)._1 && Some? (x, y)._2) /\
;     ~(Some? (x, y)._1 && None? (x, y)._2) /\ ~(Some? (x, y)._1 && Some? (x, y)._2) ==>
;     Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let compare_option’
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
       (HasType @x0 (Tm_type uu___25))
       (HasType @x1 (Tm_arrow_27cc418849843b85d0602c792e95b965 @x0 uu___25))
       (HasType @x2 (FStar.Pervasives.Native.option uu___25 @x0))
       (HasType @x3 (FStar.Pervasives.Native.option uu___25 @x0)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero FStar.Order.order))
          ;; def=Prims.fst(368,29-368,90); use=FStar.Order.fst(82,4-86,30)
          (forall ((@x5 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.Order.fst(82,4-86,30)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.Order.fst(82,4-86,30)
             (ApplyTT @x4 @x5))
            :pattern ((ApplyTT @x4 @x5))
            :qid @query.2))
          ;; def=FStar.Order.fst(83,6-83,19); use=FStar.Order.fst(83,6-83,19)
          (not
           ;; def=FStar.Order.fst(83,6-83,19); use=FStar.Order.fst(83,6-83,19)
           (and
            (BoxBool_proj_0
             (FStar.Pervasives.Native.uu___is_None
              uu___25
              @x0
              (FStar.Pervasives.Native.__proj__Mktuple2__item___1
               uu___25
               uu___25
               (FStar.Pervasives.Native.option uu___25 @x0)
               (FStar.Pervasives.Native.option uu___25 @x0)
               (FStar.Pervasives.Native.Mktuple2
                uu___25
                uu___25
                (FStar.Pervasives.Native.option uu___25 @x0)
                (FStar.Pervasives.Native.option uu___25 @x0)
                @x2
                @x3))))
            (BoxBool_proj_0
             (FStar.Pervasives.Native.uu___is_None
              uu___25
              @x0
              (FStar.Pervasives.Native.__proj__Mktuple2__item___2
               uu___25
               uu___25
               (FStar.Pervasives.Native.option uu___25 @x0)
               (FStar.Pervasives.Native.option uu___25 @x0)
               (FStar.Pervasives.Native.Mktuple2
                uu___25
                uu___25
                (FStar.Pervasives.Native.option uu___25 @x0)
                (FStar.Pervasives.Native.option uu___25 @x0)
                @x2
                @x3))))))
          ;; def=FStar.Order.fst(84,6-84,21); use=FStar.Order.fst(84,6-84,21)
          (not
           ;; def=FStar.Order.fst(84,6-84,21); use=FStar.Order.fst(84,6-84,21)
           (and
            (BoxBool_proj_0
             (FStar.Pervasives.Native.uu___is_None
              uu___25
              @x0
              (FStar.Pervasives.Native.__proj__Mktuple2__item___1
               uu___25
               uu___25
               (FStar.Pervasives.Native.option uu___25 @x0)
               (FStar.Pervasives.Native.option uu___25 @x0)
               (FStar.Pervasives.Native.Mktuple2
                uu___25
                uu___25
                (FStar.Pervasives.Native.option uu___25 @x0)
                (FStar.Pervasives.Native.option uu___25 @x0)
                @x2
                @x3))))
            (BoxBool_proj_0
             (FStar.Pervasives.Native.uu___is_Some
              uu___25
              @x0
              (FStar.Pervasives.Native.__proj__Mktuple2__item___2
               uu___25
               uu___25
               (FStar.Pervasives.Native.option uu___25 @x0)
               (FStar.Pervasives.Native.option uu___25 @x0)
               (FStar.Pervasives.Native.Mktuple2
                uu___25
                uu___25
                (FStar.Pervasives.Native.option uu___25 @x0)
                (FStar.Pervasives.Native.option uu___25 @x0)
                @x2
                @x3))))))
          ;; def=FStar.Order.fst(85,6-85,19); use=FStar.Order.fst(85,6-85,19)
          (not
           ;; def=FStar.Order.fst(85,6-85,19); use=FStar.Order.fst(85,6-85,19)
           (and
            (BoxBool_proj_0
             (FStar.Pervasives.Native.uu___is_Some
              uu___25
              @x0
              (FStar.Pervasives.Native.__proj__Mktuple2__item___1
               uu___25
               uu___25
               (FStar.Pervasives.Native.option uu___25 @x0)
               (FStar.Pervasives.Native.option uu___25 @x0)
               (FStar.Pervasives.Native.Mktuple2
                uu___25
                uu___25
                (FStar.Pervasives.Native.option uu___25 @x0)
                (FStar.Pervasives.Native.option uu___25 @x0)
                @x2
                @x3))))
            (BoxBool_proj_0
             (FStar.Pervasives.Native.uu___is_None
              uu___25
              @x0
              (FStar.Pervasives.Native.__proj__Mktuple2__item___2
               uu___25
               uu___25
               (FStar.Pervasives.Native.option uu___25 @x0)
               (FStar.Pervasives.Native.option uu___25 @x0)
               (FStar.Pervasives.Native.Mktuple2
                uu___25
                uu___25
                (FStar.Pervasives.Native.option uu___25 @x0)
                (FStar.Pervasives.Native.option uu___25 @x0)
                @x2
                @x3))))))
          ;; def=FStar.Order.fst(86,6-86,21); use=FStar.Order.fst(86,6-86,21)
          (not
           ;; def=FStar.Order.fst(86,6-86,21); use=FStar.Order.fst(86,6-86,21)
           (and
            (BoxBool_proj_0
             (FStar.Pervasives.Native.uu___is_Some
              uu___25
              @x0
              (FStar.Pervasives.Native.__proj__Mktuple2__item___1
               uu___25
               uu___25
               (FStar.Pervasives.Native.option uu___25 @x0)
               (FStar.Pervasives.Native.option uu___25 @x0)
               (FStar.Pervasives.Native.Mktuple2
                uu___25
                uu___25
                (FStar.Pervasives.Native.option uu___25 @x0)
                (FStar.Pervasives.Native.option uu___25 @x0)
                @x2
                @x3))))
            (BoxBool_proj_0
             (FStar.Pervasives.Native.uu___is_Some
              uu___25
              @x0
              (FStar.Pervasives.Native.__proj__Mktuple2__item___2
               uu___25
               uu___25
               (FStar.Pervasives.Native.option uu___25 @x0)
               (FStar.Pervasives.Native.option uu___25 @x0)
               (FStar.Pervasives.Native.Mktuple2
                uu___25
                uu___25
                (FStar.Pervasives.Native.option uu___25 @x0)
                (FStar.Pervasives.Native.option uu___25 @x0)
                @x2
                @x3)))))))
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

; QUERY ID: (FStar.Order.compare_option, 1)
; STATUS: unsat
