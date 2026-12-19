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

(declare-fun FStar.Int64.t (Dummy_sort) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Int64.t; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(27,8-27,9); use=FStar.Int64.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.Int64.t @u0)))
    :pattern ((FStar.Int64.t @u0))
    :qid constructor_distinct_FStar.Int64.t))
  :named constructor_distinct_FStar.Int64.t))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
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
;;; Fact-ids: Name FStar.Int64.t; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(27,8-27,9); use=FStar.Int64.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Int64.t @u0) Prims.eqtype)
    :pattern ((FStar.Int64.t @u0))
    :qid typing_FStar.Int64.t))
  :named typing_FStar.Int64.t))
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
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : Prims.hasEq FStar.Int64.t
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let t’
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
   ;; def=FStar.PtrdiffT.fst(20,10-20,15); use=FStar.PtrdiffT.fst(20,10-20,15)
   (or
    label_1
    ;; def=FStar.PtrdiffT.fst(20,10-20,15); use=FStar.PtrdiffT.fst(20,10-20,15)
    (Valid
     ;; def=FStar.PtrdiffT.fst(20,10-20,15); use=FStar.PtrdiffT.fst(20,10-20,15)
     (Prims.hasEq U_zero (FStar.Int64.t Dummy_value)))))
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

; QUERY ID: (FStar.PtrdiffT.t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun FStar.Int.fits (Term Term) Term)
(declare-fun FStar.Int.max_int (Term) Term)
(declare-fun FStar.Int.min_int (Term) Term)
(declare-fun FStar.PtrdiffT.fits (Term) Term)
(declare-fun FStar.PtrdiffT.max_bound (Dummy_sort) Term)
(declare-fun FStar.PtrdiffT.min_bound (Dummy_sort) Term)
(declare-fun Prims.abs (Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Minus (Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.pow2 (Term) Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_e349d153eb7a8bc306337820de96e85a () Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@x0 Term))
   (! (= (Prims.pow2 @x0) (Prims.pow2.fuel_instrumented MaxFuel @x0))
    :pattern ((Prims.pow2 @x0))
    :qid @fuel_correspondence_Prims.pow2.fuel_instrumented))
  :named @fuel_correspondence_Prims.pow2.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (= (Prims.pow2.fuel_instrumented (SFuel @u0) @x1) (Prims.pow2.fuel_instrumented ZFuel @x1))
    :pattern ((Prims.pow2.fuel_instrumented (SFuel @u0) @x1))
    :qid @fuel_irrelevance_Prims.pow2.fuel_instrumented))
  :named @fuel_irrelevance_Prims.pow2.fuel_instrumented))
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
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for FStar.PtrdiffT.fits
;;; Fact-ids: Name FStar.PtrdiffT.fits; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fst(22,4-22,8); use=FStar.PtrdiffT.fst(22,4-22,8)
  (forall ((@x0 Term))
   (! (=
     (FStar.PtrdiffT.fits @x0)
     (Prims.l_and
      (Prims.l_and
       (Prims.eq2 U_zero Prims.bool (FStar.Int.fits @x0 (BoxInt 64)) (BoxBool true))
       (Prims.b2t
        (Prims.op_LessThanOrEqual
         @x0
         (FStar.Ghost.reveal U_zero Prims.int (FStar.PtrdiffT.max_bound Dummy_value)))))
      (Prims.b2t
       (Prims.op_GreaterThanOrEqual
        @x0
        (FStar.Ghost.reveal U_zero Prims.int (FStar.PtrdiffT.min_bound Dummy_value))))))
    :pattern ((FStar.PtrdiffT.fits @x0))
    :qid defn_equation_FStar.PtrdiffT.fits))
  :named defn_equation_FStar.PtrdiffT.fits))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.Int.fits
;;; Fact-ids: Name FStar.Int.fits; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(43,4-43,8); use=FStar.Int.fsti(43,4-43,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Int.fits @x0 @x1)
     (Prims.op_AmpAmp
      (Prims.op_LessThanOrEqual (FStar.Int.min_int @x1) @x0)
      (Prims.op_LessThanOrEqual @x0 (FStar.Int.max_int @x1))))
    :pattern ((FStar.Int.fits @x0 @x1))
    :qid equation_FStar.Int.fits))
  :named equation_FStar.Int.fits))
; Equation for FStar.Int.max_int
;;; Fact-ids: Name FStar.Int.max_int; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(40,4-40,11); use=FStar.Int.fsti(40,4-40,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Int.max_int @x0)
     (Prims.op_Subtraction (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1))) (BoxInt 1)))
    :pattern ((FStar.Int.max_int @x0))
    :qid equation_FStar.Int.max_int))
  :named equation_FStar.Int.max_int))
; Equation for FStar.Int.min_int
;;; Fact-ids: Name FStar.Int.min_int; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(41,4-41,11); use=FStar.Int.fsti(41,4-41,11)
  (forall ((@x0 Term))
   (! (= (FStar.Int.min_int @x0) (Prims.op_Minus (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1)))))
    :pattern ((FStar.Int.min_int @x0))
    :qid equation_FStar.Int.min_int))
  :named equation_FStar.Int.min_int))
; Equation for FStar.PtrdiffT.fits
;;; Fact-ids: Name FStar.PtrdiffT.fits; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fst(22,4-22,8); use=FStar.PtrdiffT.fst(22,4-22,8)
  (forall ((@x0 Term))
   (! (=
     (Valid (FStar.PtrdiffT.fits @x0))
     ;; def=FStar.PtrdiffT.fst(23,2-24,34); use=FStar.PtrdiffT.fst(23,2-24,34)
     (and
      ;; def=FStar.PtrdiffT.fst(23,2-23,32); use=FStar.PtrdiffT.fst(23,2-23,32)
      (= (FStar.Int.fits @x0 (BoxInt 64)) (BoxBool true))
      ;; def=FStar.PtrdiffT.fst(24,2-24,16); use=FStar.PtrdiffT.fst(24,2-24,16)
      (<=
       (BoxInt_proj_0 @x0)
       (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.int (FStar.PtrdiffT.max_bound Dummy_value))))
      ;; def=FStar.PtrdiffT.fst(24,20-24,34); use=FStar.PtrdiffT.fst(24,20-24,34)
      (>=
       (BoxInt_proj_0 @x0)
       (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.int (FStar.PtrdiffT.min_bound Dummy_value))))))
    :pattern ((FStar.PtrdiffT.fits @x0))
    :qid equation_FStar.PtrdiffT.fits))
  :named equation_FStar.PtrdiffT.fits))
; Equation for FStar.PtrdiffT.min_bound
;;; Fact-ids: Name FStar.PtrdiffT.min_bound; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fst(14,4-14,13); use=FStar.PtrdiffT.fst(14,4-14,13)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.PtrdiffT.fst(14,4-14,13); use=FStar.PtrdiffT.fst(14,4-14,13)
     (FStar.PtrdiffT.min_bound @u0)
     (FStar.Ghost.hide
      U_zero
      Prims.int
      (Prims.op_Minus
       (Prims.op_Addition
        (FStar.Ghost.reveal U_zero Prims.int (FStar.PtrdiffT.max_bound Dummy_value))
        (BoxInt 1)))))
    :pattern
     (;; def=FStar.PtrdiffT.fst(14,4-14,13); use=FStar.PtrdiffT.fst(14,4-14,13)
      (FStar.PtrdiffT.min_bound @u0))
    :qid equation_FStar.PtrdiffT.min_bound))
  :named equation_FStar.PtrdiffT.min_bound))
; Equation for Prims.abs
;;; Fact-ids: Name Prims.abs; Namespace Prims
(assert
 (! ;; def=Prims.fst(679,4-679,7); use=Prims.fst(679,4-679,7)
  (forall ((@x0 Term))
   (! (=
     (Prims.abs @x0)
     (let ((@lb1 (Prims.op_GreaterThanOrEqual @x0 (BoxInt 0))))
      (ite (= @lb1 (BoxBool true)) @x0 (Prims.op_Minus @x0))))
    :pattern ((Prims.abs @x0))
    :qid equation_Prims.abs))
  :named equation_Prims.abs))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; Equation for Prims.pos
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (= Prims.pos Tm_refine_774ba3f728d91ead8ef40be66c9802e5) :named equation_Prims.pos))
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
; Equation for fuel-instrumented recursive function: Prims.pow2
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasType @x1 Prims.nat)
     (=
      (Prims.pow2.fuel_instrumented (SFuel @u0) @x1)
      (let ((@lb2 @x1))
       (ite
        (= @lb2 (BoxInt 0))
        (BoxInt 1)
        (Prims.op_Star
         (BoxInt 2)
         (Prims.pow2.fuel_instrumented @u0 (Prims.op_Subtraction @x1 (BoxInt 1))))))))
    :weight 0
    :pattern ((Prims.pow2.fuel_instrumented (SFuel @u0) @x1))
    :qid equation_with_fuel_Prims.pow2.fuel_instrumented))
  :named equation_with_fuel_Prims.pow2.fuel_instrumented))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named function_token_typing_Prims.pos))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_774ba3f728d91ead8ef40be66c9802e5
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_774ba3f728d91ead8ef40be66c9802e5))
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
; haseq for Tm_refine_e349d153eb7a8bc306337820de96e85a
;;; Fact-ids: Name FStar.PtrdiffT.max_bound; Namespace FStar.PtrdiffT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_e349d153eb7a8bc306337820de96e85a))
   (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero Prims.int))))
  :named haseqTm_refine_e349d153eb7a8bc306337820de96e85a))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; Lemma: FStar.Ghost.hide_reveal
;;; Fact-ids: Name FStar.Ghost.hide_reveal; Namespace FStar.Ghost
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Ghost.erased @u0 @x1)))
     ;; def=FStar.Ghost.fsti(58,21-58,43); use=FStar.Ghost.fsti(58,21-58,43)
     (= (FStar.Ghost.hide @u0 @x1 (FStar.Ghost.reveal @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Ghost.reveal @u0 @x1 @x2))
    :qid lemma_FStar.Ghost.hide_reveal))
  :named lemma_FStar.Ghost.hide_reveal))
; Lemma: FStar.Ghost.reveal_hide
;;; Fact-ids: Name FStar.Ghost.reveal_hide; Namespace FStar.Ghost
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     ;; def=FStar.Ghost.fsti(60,51-60,73); use=FStar.Ghost.fsti(60,51-60,73)
     (= (FStar.Ghost.reveal @u0 @x1 (FStar.Ghost.hide @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Ghost.hide @u0 @x1 @x2))
    :qid lemma_FStar.Ghost.reveal_hide))
  :named lemma_FStar.Ghost.reveal_hide))
; Lemma: FStar.Int.pow2_values
;;; Fact-ids: Name FStar.Int.pow2_values; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (let ((@lb1 @x0))
      (ite
       (= @lb1 (BoxInt 0))
       ;; def=FStar.Int.fsti(27,11-27,14); use=FStar.Int.fsti(27,11-27,14)
       (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 1))
       (ite
        (= @lb1 (BoxInt 1))
        ;; def=FStar.Int.fsti(28,11-28,14); use=FStar.Int.fsti(28,11-28,14)
        (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2))
        (ite
         (= @lb1 (BoxInt 8))
         ;; def=FStar.Int.fsti(29,11-29,16); use=FStar.Int.fsti(29,11-29,16)
         (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 256))
         (ite
          (= @lb1 (BoxInt 16))
          ;; def=FStar.Int.fsti(30,11-30,18); use=FStar.Int.fsti(30,11-30,18)
          (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 65536))
          (ite
           (= @lb1 (BoxInt 31))
           ;; def=FStar.Int.fsti(31,11-31,23); use=FStar.Int.fsti(31,11-31,23)
           (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2147483648))
           (ite
            (= @lb1 (BoxInt 32))
            ;; def=FStar.Int.fsti(32,11-32,23); use=FStar.Int.fsti(32,11-32,23)
            (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 4294967296))
            (ite
             (= @lb1 (BoxInt 63))
             ;; def=FStar.Int.fsti(33,11-33,32); use=FStar.Int.fsti(33,11-33,32)
             (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 9223372036854775808))
             (implies
              (= @lb1 (BoxInt 64))
              ;; def=FStar.Int.fsti(34,11-34,33); use=FStar.Int.fsti(34,11-34,33)
              (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 18446744073709551616))))))))))))
    :pattern ((Prims.pow2.fuel_instrumented ZFuel @x0))
    :qid lemma_FStar.Int.pow2_values))
  :named lemma_FStar.Int.pow2_values))
; Lemma: FStar.UInt.pow2_values
;;; Fact-ids: Name FStar.UInt.pow2_values; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (let ((@lb1 @x0))
      (ite
       (= @lb1 (BoxInt 0))
       ;; def=FStar.UInt.fsti(27,11-27,14); use=FStar.UInt.fsti(27,11-27,14)
       (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 1))
       (ite
        (= @lb1 (BoxInt 1))
        ;; def=FStar.UInt.fsti(28,11-28,14); use=FStar.UInt.fsti(28,11-28,14)
        (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2))
        (ite
         (= @lb1 (BoxInt 8))
         ;; def=FStar.UInt.fsti(29,11-29,16); use=FStar.UInt.fsti(29,11-29,16)
         (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 256))
         (ite
          (= @lb1 (BoxInt 16))
          ;; def=FStar.UInt.fsti(30,11-30,18); use=FStar.UInt.fsti(30,11-30,18)
          (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 65536))
          (ite
           (= @lb1 (BoxInt 31))
           ;; def=FStar.UInt.fsti(31,11-31,23); use=FStar.UInt.fsti(31,11-31,23)
           (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2147483648))
           (ite
            (= @lb1 (BoxInt 32))
            ;; def=FStar.UInt.fsti(32,11-32,23); use=FStar.UInt.fsti(32,11-32,23)
            (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 4294967296))
            (ite
             (= @lb1 (BoxInt 63))
             ;; def=FStar.UInt.fsti(33,11-33,32); use=FStar.UInt.fsti(33,11-33,32)
             (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 9223372036854775808))
             (ite
              (= @lb1 (BoxInt 64))
              ;; def=FStar.UInt.fsti(34,11-34,33); use=FStar.UInt.fsti(34,11-34,33)
              (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 18446744073709551616))
              (implies
               (= @lb1 (BoxInt 128))
               ;; def=FStar.UInt.fsti(35,12-35,49); use=FStar.UInt.fsti(35,12-35,49)
               (=
                (Prims.pow2.fuel_instrumented ZFuel @x0)
                (BoxInt 340282366920938463463374607431768211456)))))))))))))
    :pattern ((Prims.pow2.fuel_instrumented ZFuel @x0))
    :qid lemma_FStar.UInt.pow2_values))
  :named lemma_FStar.UInt.pow2_values))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
;;; Fact-ids: Name Prims.op_GreaterThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(544,4-544,25); use=Prims.fst(544,4-544,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Prims.op_GreaterThanOrEqual @x0 @x1)
     (BoxBool (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_GreaterThanOrEqual))
  :named primitive_Prims.op_GreaterThanOrEqual))
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
  (forall ((@x0 Term))
   (! (= (Prims.op_Minus @x0) (BoxInt (- (BoxInt_proj_0 @x0))))
    :pattern ((Prims.op_Minus @x0))
    :qid primitive_Prims.op_Minus))
  :named primitive_Prims.op_Minus))
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Star @x0 @x1) (BoxInt (* (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid primitive_Prims.op_Star))
  :named primitive_Prims.op_Star))
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! ;; def=Prims.fst(645,11-645,24); use=Prims.fst(645,11-645,24)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_774ba3f728d91ead8ef40be66c9802e5)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
    :qid refinement_interpretation_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
  :named refinement_interpretation_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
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
;;; Fact-ids: Name FStar.PtrdiffT.max_bound; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fst(13,16-13,49); use=FStar.PtrdiffT.fst(13,16-13,49)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_e349d153eb7a8bc306337820de96e85a)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero Prims.int))
      ;; def=FStar.PtrdiffT.fst(13,31-13,47); use=FStar.PtrdiffT.fst(13,31-13,47)
      (>=
       (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.int @x1))
       (BoxInt_proj_0 (Prims.op_Subtraction (Prims.pow2 (BoxInt 15)) (BoxInt 1))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_e349d153eb7a8bc306337820de96e85a))
    :qid refinement_interpretation_Tm_refine_e349d153eb7a8bc306337820de96e85a))
  :named refinement_interpretation_Tm_refine_e349d153eb7a8bc306337820de96e85a))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Tm_refine_774ba3f728d91ead8ef40be66c9802e5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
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
;;; Fact-ids: Name FStar.PtrdiffT.max_bound; Namespace FStar.PtrdiffT
(assert
 (! (HasType Tm_refine_e349d153eb7a8bc306337820de96e85a (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_e349d153eb7a8bc306337820de96e85a))
; Typing correspondence of token to term
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasType @x1 Prims.nat) (HasType (Prims.pow2.fuel_instrumented @u0 @x1) Prims.pos))
    :pattern ((Prims.pow2.fuel_instrumented @u0 @x1))
    :qid token_correspondence_Prims.pow2.fuel_instrumented))
  :named token_correspondence_Prims.pow2.fuel_instrumented))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Ghost.erased @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid typing_FStar.Ghost.erased))
  :named typing_FStar.Ghost.erased))
; free var typing
;;; Fact-ids: Name FStar.Ghost.hide; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(55,4-55,8); use=FStar.Ghost.fsti(55,4-55,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Ghost.hide @u0 @x1 @x2) (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.hide @u0 @x1 @x2))
    :qid typing_FStar.Ghost.hide))
  :named typing_FStar.Ghost.hide))
; free var typing
;;; Fact-ids: Name FStar.Ghost.reveal; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(53,4-53,10); use=FStar.Ghost.fsti(53,4-53,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Ghost.erased @u0 @x1)))
     (HasType (FStar.Ghost.reveal @u0 @x1 @x2) @x1))
    :pattern ((FStar.Ghost.reveal @u0 @x1 @x2))
    :qid typing_FStar.Ghost.reveal))
  :named typing_FStar.Ghost.reveal))
; free var typing
;;; Fact-ids: Name FStar.Int.fits; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(43,4-43,8); use=FStar.Int.fsti(43,4-43,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
     (HasType (FStar.Int.fits @x0 @x1) Prims.bool))
    :pattern ((FStar.Int.fits @x0 @x1))
    :qid typing_FStar.Int.fits))
  :named typing_FStar.Int.fits))
; free var typing
;;; Fact-ids: Name FStar.Int.max_int; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(40,4-40,11); use=FStar.Int.fsti(40,4-40,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.pos) (HasType (FStar.Int.max_int @x0) Prims.int))
    :pattern ((FStar.Int.max_int @x0))
    :qid typing_FStar.Int.max_int))
  :named typing_FStar.Int.max_int))
; free var typing
;;; Fact-ids: Name FStar.Int.min_int; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(41,4-41,11); use=FStar.Int.fsti(41,4-41,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.pos) (HasType (FStar.Int.min_int @x0) Prims.int))
    :pattern ((FStar.Int.min_int @x0))
    :qid typing_FStar.Int.min_int))
  :named typing_FStar.Int.min_int))
; free var typing
;;; Fact-ids: Name FStar.PtrdiffT.fits; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fst(22,4-22,8); use=FStar.PtrdiffT.fst(22,4-22,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (FStar.PtrdiffT.fits @x0) Prims.prop))
    :pattern ((FStar.PtrdiffT.fits @x0))
    :qid typing_FStar.PtrdiffT.fits))
  :named typing_FStar.PtrdiffT.fits))
; free var typing
;;; Fact-ids: Name FStar.PtrdiffT.max_bound; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fst(13,4-13,13); use=FStar.PtrdiffT.fst(13,4-13,13)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.PtrdiffT.max_bound @u0) Tm_refine_e349d153eb7a8bc306337820de96e85a)
    :pattern ((FStar.PtrdiffT.max_bound @u0))
    :qid typing_FStar.PtrdiffT.max_bound))
  :named typing_FStar.PtrdiffT.max_bound))
; free var typing
;;; Fact-ids: Name FStar.PtrdiffT.min_bound; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fst(14,4-14,13); use=FStar.PtrdiffT.fst(14,4-14,13)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.PtrdiffT.min_bound @u0) (FStar.Ghost.erased U_zero Prims.int))
    :pattern ((FStar.PtrdiffT.min_bound @u0))
    :qid typing_FStar.PtrdiffT.min_bound))
  :named typing_FStar.PtrdiffT.min_bound))
; free var typing
;;; Fact-ids: Name Prims.abs; Namespace Prims
(assert
 (! ;; def=Prims.fst(679,4-679,7); use=Prims.fst(679,4-679,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (Prims.abs @x0) Prims.int))
    :pattern ((Prims.abs @x0))
    :qid typing_Prims.abs))
  :named typing_Prims.abs))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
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
; free var typing
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.bool) (HasType @x1 Prims.bool))
     (HasType (Prims.op_AmpAmp @x0 @x1) Prims.bool))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid typing_Prims.op_AmpAmp))
  :named typing_Prims.op_AmpAmp))
; free var typing
;;; Fact-ids: Name Prims.op_GreaterThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(544,4-544,25); use=Prims.fst(544,4-544,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_GreaterThanOrEqual @x0 @x1) Prims.bool))
    :pattern ((Prims.op_GreaterThanOrEqual @x0 @x1))
    :qid typing_Prims.op_GreaterThanOrEqual))
  :named typing_Prims.op_GreaterThanOrEqual))
; free var typing
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_LessThanOrEqual @x0 @x1) Prims.bool))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid typing_Prims.op_LessThanOrEqual))
  :named typing_Prims.op_LessThanOrEqual))
; free var typing
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (Prims.op_Minus @x0) Prims.int))
    :pattern ((Prims.op_Minus @x0))
    :qid typing_Prims.op_Minus))
  :named typing_Prims.op_Minus))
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
; free var typing
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_Subtraction @x0 @x1) Prims.int))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid typing_Prims.op_Subtraction))
  :named typing_Prims.op_Subtraction))
; free var typing
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named typing_Prims.pos))
; free var typing
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (Prims.pow2 @x0) Prims.pos))
    :pattern ((Prims.pow2 @x0))
    :qid typing_Prims.pow2))
  :named typing_Prims.pow2))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: Prims.int) (y: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     Prims.abs x < Prims.abs y /\ FStar.PtrdiffT.fits y /\
;     (forall (pure_result: Prims.unit). FStar.PtrdiffT.fits x ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fits_lt’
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
      (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.PtrdiffT.fsti(11,13-11,26); use=FStar.PtrdiffT.fst(26,18-26,20)
          (< (BoxInt_proj_0 (Prims.abs @x0)) (BoxInt_proj_0 (Prims.abs @x1)))
          ;; def=FStar.PtrdiffT.fsti(11,30-11,36); use=FStar.PtrdiffT.fst(26,18-26,20)
          (Valid
           ;; def=FStar.PtrdiffT.fsti(11,30-11,36); use=FStar.PtrdiffT.fst(26,18-26,20)
           (FStar.PtrdiffT.fits @x1))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(26,18-26,20)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.PtrdiffT.fsti(12,11-12,19); use=FStar.PtrdiffT.fst(26,18-26,20)
              (or
               label_2
               ;; def=FStar.PtrdiffT.fsti(12,11-12,19); use=FStar.PtrdiffT.fst(26,18-26,20)
               (Valid
                ;; def=FStar.PtrdiffT.fsti(12,11-12,19); use=FStar.PtrdiffT.fst(26,18-26,20)
                (FStar.PtrdiffT.fits @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(26,18-26,20)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(26,18-26,20)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(26,18-26,20)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(26,18-26,20)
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

; QUERY ID: (FStar.PtrdiffT.fits_lt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Int.int_t (Term) Term)
(declare-fun FStar.Int.size (Term Term) Term)
(declare-fun FStar.Int64.int_to_t (Term) Term)
(declare-fun FStar.Int64.v (Term) Term)
(declare-fun FStar.PtrdiffT.t (Dummy_sort) Term)
(declare-fun Tm_refine_20b9727bfb368ca1ad6e64242df43812 (Term) Term)
(declare-fun Tm_refine_c156ecc6eab05d1687a383ef171435eb (Term) Term)
(declare-fun Tm_refine_f04f7d37cc47c92befa69b316f20c62f () Term)
; Equation for FStar.Int.int_t
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,5-47,10); use=FStar.Int.fsti(47,5-47,10)
  (forall ((@x0 Term))
   (! (= (FStar.Int.int_t @x0) (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0))
    :pattern ((FStar.Int.int_t @x0))
    :qid equation_FStar.Int.int_t))
  :named equation_FStar.Int.int_t))
; Equation for FStar.Int.size
;;; Fact-ids: Name FStar.Int.size; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(44,4-44,8); use=FStar.Int.fsti(44,4-44,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Int.size @x0 @x1) (Prims.b2t (FStar.Int.fits @x0 @x1)))
    :pattern ((FStar.Int.size @x0 @x1))
    :qid equation_FStar.Int.size))
  :named equation_FStar.Int.size))
; Equation for FStar.PtrdiffT.t
;;; Fact-ids: Name FStar.PtrdiffT.t; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fst(20,4-20,5); use=FStar.PtrdiffT.fst(20,4-20,5)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.PtrdiffT.fst(20,4-20,5); use=FStar.PtrdiffT.fst(20,4-20,5)
     (FStar.PtrdiffT.t @u0)
     Tm_refine_f04f7d37cc47c92befa69b316f20c62f)
    :pattern
     (;; def=FStar.PtrdiffT.fst(20,4-20,5); use=FStar.PtrdiffT.fst(20,4-20,5)
      (FStar.PtrdiffT.t @u0))
    :qid equation_FStar.PtrdiffT.t))
  :named equation_FStar.PtrdiffT.t))
; haseq for Tm_refine_20b9727bfb368ca1ad6e64242df43812
;;; Fact-ids: Name FStar.Int64.int_to_t; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(33,32-33,33); use=FStar.Int64.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_20b9727bfb368ca1ad6e64242df43812 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Int64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_20b9727bfb368ca1ad6e64242df43812 @x0))))
    :qid haseqTm_refine_20b9727bfb368ca1ad6e64242df43812))
  :named haseqTm_refine_20b9727bfb368ca1ad6e64242df43812))
; haseq for Tm_refine_c156ecc6eab05d1687a383ef171435eb
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,36); use=FStar.Int.fsti(47,21-47,36)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0))))
    :qid haseqTm_refine_c156ecc6eab05d1687a383ef171435eb))
  :named haseqTm_refine_c156ecc6eab05d1687a383ef171435eb))
; haseq for Tm_refine_f04f7d37cc47c92befa69b316f20c62f
;;; Fact-ids: Name FStar.PtrdiffT.t; Namespace FStar.PtrdiffT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f04f7d37cc47c92befa69b316f20c62f))
   (Valid (Prims.hasEq U_zero (FStar.Int64.t Dummy_value))))
  :named haseqTm_refine_f04f7d37cc47c92befa69b316f20c62f))
; Lemma: FStar.Int64.uv_inv
;;; Fact-ids: Name FStar.Int64.uv_inv; Namespace FStar.Int64
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int64.t Dummy_value))
     ;; def=FStar.Int64.fsti(38,11-38,32); use=FStar.Int64.fsti(38,11-38,32)
     (= (FStar.Int64.int_to_t (FStar.Int64.v @x0)) @x0))
    :pattern ((FStar.Int64.v @x0))
    :qid lemma_FStar.Int64.uv_inv))
  :named lemma_FStar.Int64.uv_inv))
; Lemma: FStar.Int64.vu_inv
;;; Fact-ids: Name FStar.Int64.vu_inv; Namespace FStar.Int64
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 64)))
     ;; def=FStar.Int64.fsti(42,11-42,32); use=FStar.Int64.fsti(42,11-42,32)
     (= (FStar.Int64.v (FStar.Int64.int_to_t @x0)) @x0))
    :pattern ((FStar.Int64.int_to_t @x0))
    :qid lemma_FStar.Int64.vu_inv))
  :named lemma_FStar.Int64.vu_inv))
; Lemma: FStar.PtrdiffT.fits_lt
;;; Fact-ids: Name FStar.PtrdiffT.fits_lt; Namespace FStar.PtrdiffT
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Prims.int)
      (HasType @x1 Prims.int)
      ;; def=FStar.PtrdiffT.fsti(11,13-11,26); use=FStar.PtrdiffT.fst(26,4-26,11)
      (< (BoxInt_proj_0 (Prims.abs @x0)) (BoxInt_proj_0 (Prims.abs @x1)))
      ;; def=FStar.PtrdiffT.fsti(11,30-11,36); use=FStar.PtrdiffT.fst(26,4-26,11)
      (Valid
       ;; def=FStar.PtrdiffT.fsti(11,30-11,36); use=FStar.PtrdiffT.fst(26,4-26,11)
       (FStar.PtrdiffT.fits @x1)))
     ;; def=FStar.PtrdiffT.fsti(12,11-12,19); use=FStar.PtrdiffT.fst(26,4-26,11)
     (Valid
      ;; def=FStar.PtrdiffT.fsti(12,11-12,19); use=FStar.PtrdiffT.fst(26,4-26,11)
      (FStar.PtrdiffT.fits @x0)))
    :pattern ((FStar.PtrdiffT.fits @x0) (FStar.PtrdiffT.fits @x1))
    :qid lemma_FStar.PtrdiffT.fits_lt))
  :named lemma_FStar.PtrdiffT.fits_lt))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int64.int_to_t; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(33,32-33,33); use=FStar.Int64.fsti(33,32-33,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_20b9727bfb368ca1ad6e64242df43812 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int64.t Dummy_value))
      ;; def=FStar.Int64.fsti(35,21-35,28); use=FStar.Int64.fsti(35,21-35,28)
      (= (FStar.Int64.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_20b9727bfb368ca1ad6e64242df43812 @x2)))
    :qid refinement_interpretation_Tm_refine_20b9727bfb368ca1ad6e64242df43812))
  :named refinement_interpretation_Tm_refine_20b9727bfb368ca1ad6e64242df43812))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,36); use=FStar.Int.fsti(47,21-47,36)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(47,27-47,35)
      (Valid
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(47,27-47,35)
       (FStar.Int.size @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x2)))
    :qid refinement_interpretation_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
  :named refinement_interpretation_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
; refinement_interpretation
;;; Fact-ids: Name FStar.PtrdiffT.t; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fst(20,8-20,62); use=FStar.PtrdiffT.fst(20,8-20,62)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_f04f7d37cc47c92befa69b316f20c62f)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int64.t Dummy_value))
      ;; def=FStar.PtrdiffT.fst(20,16-20,36); use=FStar.PtrdiffT.fst(20,16-20,36)
      (>=
       (BoxInt_proj_0 (FStar.Int64.v @x1))
       (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.int (FStar.PtrdiffT.min_bound Dummy_value))))
      ;; def=FStar.PtrdiffT.fst(20,40-20,60); use=FStar.PtrdiffT.fst(20,40-20,60)
      (<=
       (BoxInt_proj_0 (FStar.Int64.v @x1))
       (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.int (FStar.PtrdiffT.max_bound Dummy_value))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f04f7d37cc47c92befa69b316f20c62f))
    :qid refinement_interpretation_Tm_refine_f04f7d37cc47c92befa69b316f20c62f))
  :named refinement_interpretation_Tm_refine_f04f7d37cc47c92befa69b316f20c62f))
; refinement kinding
;;; Fact-ids: Name FStar.Int64.int_to_t; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(33,32-33,33); use=FStar.Int64.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_20b9727bfb368ca1ad6e64242df43812 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_20b9727bfb368ca1ad6e64242df43812 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_20b9727bfb368ca1ad6e64242df43812))
  :named refinement_kinding_Tm_refine_20b9727bfb368ca1ad6e64242df43812))
; refinement kinding
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,36); use=FStar.Int.fsti(47,21-47,36)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
  :named refinement_kinding_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
; refinement kinding
;;; Fact-ids: Name FStar.PtrdiffT.t; Namespace FStar.PtrdiffT
(assert
 (! (HasType Tm_refine_f04f7d37cc47c92befa69b316f20c62f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f04f7d37cc47c92befa69b316f20c62f))
; free var typing
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,5-47,10); use=FStar.Int.fsti(47,5-47,10)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.pos) (HasType (FStar.Int.int_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.Int.int_t @x0))
    :qid typing_FStar.Int.int_t))
  :named typing_FStar.Int.int_t))
; free var typing
;;; Fact-ids: Name FStar.Int.size; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(44,4-44,8); use=FStar.Int.fsti(44,4-44,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
     (HasType (FStar.Int.size @x0 @x1) Prims.prop))
    :pattern ((FStar.Int.size @x0 @x1))
    :qid typing_FStar.Int.size))
  :named typing_FStar.Int.size))
; free var typing
;;; Fact-ids: Name FStar.Int64.int_to_t; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(33,4-33,12); use=FStar.Int64.fsti(33,4-33,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 64)))
     (HasType (FStar.Int64.int_to_t @x0) (Tm_refine_20b9727bfb368ca1ad6e64242df43812 @x0)))
    :pattern ((FStar.Int64.int_to_t @x0))
    :qid typing_FStar.Int64.int_to_t))
  :named typing_FStar.Int64.int_to_t))
; free var typing
;;; Fact-ids: Name FStar.Int64.v; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(29,4-29,5); use=FStar.Int64.fsti(29,4-29,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int64.t Dummy_value))
     (HasType (FStar.Int64.v @x0) (FStar.Int.int_t (BoxInt 64))))
    :pattern ((FStar.Int64.v @x0))
    :qid typing_FStar.Int64.v))
  :named typing_FStar.Int64.v))
; free var typing
;;; Fact-ids: Name FStar.PtrdiffT.t; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fst(20,4-20,5); use=FStar.PtrdiffT.fst(20,4-20,5)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.PtrdiffT.t @u0) Prims.eqtype)
    :pattern ((FStar.PtrdiffT.t @u0))
    :qid typing_FStar.PtrdiffT.t))
  :named typing_FStar.PtrdiffT.t))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.PtrdiffT.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.int).
;     (forall (pure_result: Prims.int). FStar.PtrdiffT.fits pure_result ==> p pure_result) ==>
;     (forall (return_val: FStar.Int.int_t 64). return_val == FStar.Int64.v x ==> p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let v’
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
      (HasType @x0 (FStar.PtrdiffT.t Dummy_value))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.int))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(29,2-29,9)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.int))
              ;; def=FStar.PtrdiffT.fsti(18,21-18,27); use=FStar.PtrdiffT.fst(29,2-29,9)
              (or
               label_2
               ;; def=FStar.PtrdiffT.fsti(18,21-18,27); use=FStar.PtrdiffT.fst(29,2-29,9)
               (Valid
                ;; def=FStar.PtrdiffT.fsti(18,21-18,27); use=FStar.PtrdiffT.fst(29,2-29,9)
                (FStar.PtrdiffT.fits @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(29,2-29,9)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(29,2-29,9)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(29,2-29,9)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(29,2-29,9)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=FStar.PtrdiffT.fst(29,2-29,9)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 (FStar.Int.int_t (BoxInt 64)))
             ;; def=Prims.fst(322,26-322,41); use=FStar.PtrdiffT.fst(29,2-29,9)
             (= @x2 (FStar.Int64.v @x0)))
            ;; def=Prims.fst(322,46-322,58); use=FStar.PtrdiffT.fst(29,2-29,9)
            (Valid
             ;; def=Prims.fst(322,46-322,58); use=FStar.PtrdiffT.fst(29,2-29,9)
             (ApplyTT @x1 @x2)))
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

; QUERY ID: (FStar.PtrdiffT.v, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.PtrdiffT.v (Term) Term)
(declare-fun Tm_refine_6b07a7df7c7c19089ed2c63d6620b5f0 () Term)
; Equation for FStar.PtrdiffT.v
;;; Fact-ids: Name FStar.PtrdiffT.v; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fst(28,4-28,5); use=FStar.PtrdiffT.fst(28,4-28,5)
  (forall ((@x0 Term))
   (! (= (FStar.PtrdiffT.v @x0) (FStar.Int64.v @x0))
    :pattern ((FStar.PtrdiffT.v @x0))
    :qid equation_FStar.PtrdiffT.v))
  :named equation_FStar.PtrdiffT.v))
; haseq for Tm_refine_6b07a7df7c7c19089ed2c63d6620b5f0
;;; Fact-ids: Name FStar.PtrdiffT.v; Namespace FStar.PtrdiffT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_6b07a7df7c7c19089ed2c63d6620b5f0))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_6b07a7df7c7c19089ed2c63d6620b5f0))
; refinement_interpretation
;;; Fact-ids: Name FStar.PtrdiffT.v; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fsti(16,20-16,23); use=FStar.PtrdiffT.fst(28,4-28,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_6b07a7df7c7c19089ed2c63d6620b5f0)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.PtrdiffT.fsti(18,21-18,27); use=FStar.PtrdiffT.fst(28,4-28,5)
      (Valid
       ;; def=FStar.PtrdiffT.fsti(18,21-18,27); use=FStar.PtrdiffT.fst(28,4-28,5)
       (FStar.PtrdiffT.fits @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_6b07a7df7c7c19089ed2c63d6620b5f0))
    :qid refinement_interpretation_Tm_refine_6b07a7df7c7c19089ed2c63d6620b5f0))
  :named refinement_interpretation_Tm_refine_6b07a7df7c7c19089ed2c63d6620b5f0))
; refinement kinding
;;; Fact-ids: Name FStar.PtrdiffT.v; Namespace FStar.PtrdiffT
(assert
 (! (HasType Tm_refine_6b07a7df7c7c19089ed2c63d6620b5f0 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_6b07a7df7c7c19089ed2c63d6620b5f0))
; free var typing
;;; Fact-ids: Name FStar.PtrdiffT.v; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fst(28,4-28,5); use=FStar.PtrdiffT.fst(28,4-28,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.PtrdiffT.t Dummy_value))
     (HasType (FStar.PtrdiffT.v @x0) Tm_refine_6b07a7df7c7c19089ed2c63d6620b5f0))
    :pattern ((FStar.PtrdiffT.v @x0))
    :qid typing_FStar.PtrdiffT.v))
  :named typing_FStar.PtrdiffT.v))
(push) ;; push{1
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: Prims.int).
;   (forall (p: Prims.pure_post FStar.PtrdiffT.t).
;       FStar.PtrdiffT.fits x /\
;       (forall (pure_result: FStar.PtrdiffT.t). FStar.PtrdiffT.v pure_result == x ==> p pure_result) ==>
;       FStar.Int.size x 64 /\
;       (forall (any_result: Prims.int).
;           x == any_result ==>
;           (forall (pure_result: FStar.Int64.t).
;               FStar.Int64.v pure_result = x ==>
;               FStar.Int64.int_to_t x == pure_result ==>
;               FStar.Int64.v (FStar.Int64.int_to_t x) >= FStar.PtrdiffT.min_bound /\
;               FStar.Int64.v (FStar.Int64.int_to_t x) <= FStar.PtrdiffT.max_bound /\
;               (forall (return_val: FStar.PtrdiffT.t).
;                   return_val == FStar.Int64.int_to_t x ==>
;                   return_val == FStar.Int64.int_to_t x ==>
;                   (forall (return_val: FStar.PtrdiffT.t). return_val == return_val ==> p return_val)
;               )))) /\
;   (forall (p: Prims.pure_post FStar.PtrdiffT.t).
;       FStar.PtrdiffT.fits x /\
;       (forall (pure_result: FStar.PtrdiffT.t). FStar.PtrdiffT.v pure_result == x ==> p pure_result) ==>
;       FStar.PtrdiffT.fits x /\
;       (forall (pure_result: FStar.PtrdiffT.t).
;           FStar.PtrdiffT.v pure_result == x ==>
;           pure_result == FStar.Int64.int_to_t x ==>
;           (forall (return_val: FStar.PtrdiffT.t). return_val == pure_result ==> p return_val)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let int_to_t’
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
      (HasType @x0 Prims.int)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero (FStar.PtrdiffT.t Dummy_value)))
           ;; def=FStar.PtrdiffT.fst(32,12-32,20); use=FStar.PtrdiffT.fst(34,4-34,18)
           (Valid
            ;; def=FStar.PtrdiffT.fst(32,12-32,20); use=FStar.PtrdiffT.fst(34,4-34,18)
            (FStar.PtrdiffT.fits @x0))
           ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(34,4-34,18)
           (forall ((@x2 Term))
            (! (implies
              (and
               (or label_1 (HasType @x2 (FStar.PtrdiffT.t Dummy_value)))
               ;; def=FStar.PtrdiffT.fst(33,21-33,29); use=FStar.PtrdiffT.fst(34,4-34,18)
               (or
                label_2
                ;; def=FStar.PtrdiffT.fst(33,21-33,29); use=FStar.PtrdiffT.fst(34,4-34,18)
                (= (FStar.PtrdiffT.v @x2) @x0)))
              ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(34,4-34,18)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(34,4-34,18)
               (ApplyTT @x1 @x2)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(34,4-34,18)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(34,4-34,18)
                (ApplyTT @x1 @x2)))
             :qid @query.2)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.PtrdiffT.fst(34,4-34,18)
          (and
           ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.PtrdiffT.fst(34,17-34,18)
           (or
            label_3
            ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.PtrdiffT.fst(34,17-34,18)
            (Valid
             ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.PtrdiffT.fst(34,17-34,18)
             (FStar.Int.size @x0 (BoxInt 64))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.PtrdiffT.fst(34,4-34,18)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.int)
               ;; def=FStar.Int64.fsti(33,14-33,15); use=FStar.PtrdiffT.fst(34,4-34,18)
               (= @x0 @x2))
              ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(34,8-34,16)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.Int64.t Dummy_value))
                  ;; def=FStar.Int64.fsti(35,21-35,28); use=FStar.PtrdiffT.fst(34,8-34,16)
                  (= (FStar.Int64.v @x3) @x0)
                  ;; def=FStar.PtrdiffT.fst(31,29-34,18); use=FStar.PtrdiffT.fst(34,4-34,18)
                  (= (FStar.Int64.int_to_t @x0) @x3))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.PtrdiffT.fst(34,4-34,18)
                 (and
                  ;; def=FStar.PtrdiffT.fst(20,16-20,36); use=FStar.PtrdiffT.fst(34,4-34,18)
                  (or
                   label_4
                   ;; def=FStar.PtrdiffT.fst(20,16-20,36); use=FStar.PtrdiffT.fst(34,4-34,18)
                   (>=
                    (BoxInt_proj_0 (FStar.Int64.v (FStar.Int64.int_to_t @x0)))
                    (BoxInt_proj_0
                     (FStar.Ghost.reveal U_zero Prims.int (FStar.PtrdiffT.min_bound Dummy_value)))))
                  ;; def=FStar.PtrdiffT.fst(20,40-20,60); use=FStar.PtrdiffT.fst(34,4-34,18)
                  (or
                   label_5
                   ;; def=FStar.PtrdiffT.fst(20,40-20,60); use=FStar.PtrdiffT.fst(34,4-34,18)
                   (<=
                    (BoxInt_proj_0 (FStar.Int64.v (FStar.Int64.int_to_t @x0)))
                    (BoxInt_proj_0
                     (FStar.Ghost.reveal U_zero Prims.int (FStar.PtrdiffT.max_bound Dummy_value)))))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.PtrdiffT.fst(34,4-34,18)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (FStar.PtrdiffT.t Dummy_value))
                      ;; def=Prims.fst(322,26-322,41); use=FStar.PtrdiffT.fst(34,4-34,18)
                      (= @x4 (FStar.Int64.int_to_t @x0))
                      ;; def=FStar.PtrdiffT.fst(31,29-34,18); use=FStar.PtrdiffT.fst(34,4-34,18)
                      (= @x4 (FStar.Int64.int_to_t @x0)))
                     ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (FStar.PtrdiffT.t Dummy_value))
                         ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                         (= @x5 @x4))
                        ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                        (Valid
                         ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                         (ApplyTT @x1 @x5)))
                       :qid @query.6)))
                    :qid @query.5))))
                :qid @query.4)))
             :qid @query.3))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero (FStar.PtrdiffT.t Dummy_value)))
           ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fst(34,4-34,18)
           (Valid
            ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fst(34,4-34,18)
            (FStar.PtrdiffT.fits @x0))
           ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(34,4-34,18)
           (forall ((@x2 Term))
            (! (implies
              (and
               (or label_6 (HasType @x2 (FStar.PtrdiffT.t Dummy_value)))
               ;; def=FStar.PtrdiffT.fsti(23,21-23,29); use=FStar.PtrdiffT.fst(34,4-34,18)
               (or
                label_7
                ;; def=FStar.PtrdiffT.fsti(23,21-23,29); use=FStar.PtrdiffT.fst(34,4-34,18)
                (= (FStar.PtrdiffT.v @x2) @x0)))
              ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(34,4-34,18)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(34,4-34,18)
               (ApplyTT @x1 @x2)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(34,4-34,18)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(34,4-34,18)
                (ApplyTT @x1 @x2)))
             :qid @query.8)))
          ;; def=Prims.fst(409,29-409,97); use=FStar.PtrdiffT.fst(34,4-34,18)
          (and
           ;; def=FStar.PtrdiffT.fst(32,12-32,20); use=FStar.PtrdiffT.fst(34,4-34,18)
           (or
            label_8
            ;; def=FStar.PtrdiffT.fst(32,12-32,20); use=FStar.PtrdiffT.fst(34,4-34,18)
            (Valid
             ;; def=FStar.PtrdiffT.fst(32,12-32,20); use=FStar.PtrdiffT.fst(34,4-34,18)
             (FStar.PtrdiffT.fits @x0)))
           ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(34,4-34,18)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (FStar.PtrdiffT.t Dummy_value))
               ;; def=FStar.PtrdiffT.fst(33,21-33,29); use=FStar.PtrdiffT.fst(34,4-34,18)
               (= (FStar.PtrdiffT.v @x2) @x0)
               ;; def=FStar.PtrdiffT.fst(34,4-34,18); use=FStar.PtrdiffT.fst(34,4-34,18)
               (= @x2 (FStar.Int64.int_to_t @x0)))
              ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (FStar.PtrdiffT.t Dummy_value))
                  ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                  (= @x3 @x2))
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (Valid
                  ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                  (ApplyTT @x1 @x3)))
                :qid @query.10)))
             :qid @query.9))))
         :qid @query.7))))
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

; QUERY ID: (FStar.PtrdiffT.int_to_t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PtrdiffT.fsti(27,4-29,18); use=FStar.PtrdiffT.fsti(27,4-27,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; Encoding query formula : forall (x: FStar.PtrdiffT.t) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.int).
;     FStar.PtrdiffT.fits pure_result ==>
;     FStar.PtrdiffT.v x == pure_result ==> FStar.PtrdiffT.fits (FStar.PtrdiffT.v x)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.PtrdiffT.ptrdiff_v_inj’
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
   ;; def=FStar.PtrdiffT.fsti(26,0-29,18); use=FStar.PtrdiffT.fsti(26,0-29,18)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.PtrdiffT.t Dummy_value))
       (HasType @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fsti(28,23-28,24)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Prims.int)
          ;; def=FStar.PtrdiffT.fsti(18,21-18,27); use=FStar.PtrdiffT.fsti(28,23-28,24)
          (Valid
           ;; def=FStar.PtrdiffT.fsti(18,21-18,27); use=FStar.PtrdiffT.fsti(28,23-28,24)
           (FStar.PtrdiffT.fits @x2))
          ;; def=FStar.PtrdiffT.fsti(21,14-28,27); use=FStar.PtrdiffT.fsti(28,13-28,32)
          (= (FStar.PtrdiffT.v @x0) @x2))
         ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fsti(28,13-28,21)
         (or
          label_1
          ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fsti(28,13-28,21)
          (Valid
           ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fsti(28,13-28,21)
           (FStar.PtrdiffT.fits (FStar.PtrdiffT.v @x0)))))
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

; QUERY ID: (FStar.PtrdiffT.ptrdiff_v_inj, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.PtrdiffT.int_to_t (Term) Term)
(declare-fun Tm_refine_bff94bf9db2838b87e323ffa2e0989a4 (Term) Term)
; Equation for FStar.PtrdiffT.int_to_t
;;; Fact-ids: Name FStar.PtrdiffT.int_to_t; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fst(31,4-31,12); use=FStar.PtrdiffT.fst(31,4-31,12)
  (forall ((@x0 Term))
   (! (= (FStar.PtrdiffT.int_to_t @x0) (FStar.Int64.int_to_t @x0))
    :pattern ((FStar.PtrdiffT.int_to_t @x0))
    :qid equation_FStar.PtrdiffT.int_to_t))
  :named equation_FStar.PtrdiffT.int_to_t))
; haseq for Tm_refine_bff94bf9db2838b87e323ffa2e0989a4
;;; Fact-ids: Name FStar.PtrdiffT.int_to_t; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fsti(21,29-21,30); use=FStar.PtrdiffT.fst(31,4-31,12)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bff94bf9db2838b87e323ffa2e0989a4 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.PtrdiffT.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bff94bf9db2838b87e323ffa2e0989a4 @x0))))
    :qid haseqTm_refine_bff94bf9db2838b87e323ffa2e0989a4))
  :named haseqTm_refine_bff94bf9db2838b87e323ffa2e0989a4))
; refinement_interpretation
;;; Fact-ids: Name FStar.PtrdiffT.int_to_t; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fsti(21,29-21,30); use=FStar.PtrdiffT.fst(31,4-31,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bff94bf9db2838b87e323ffa2e0989a4 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.PtrdiffT.t Dummy_value))
      ;; def=FStar.PtrdiffT.fsti(23,21-23,29); use=FStar.PtrdiffT.fst(31,4-31,12)
      (= (FStar.PtrdiffT.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bff94bf9db2838b87e323ffa2e0989a4 @x2)))
    :qid refinement_interpretation_Tm_refine_bff94bf9db2838b87e323ffa2e0989a4))
  :named refinement_interpretation_Tm_refine_bff94bf9db2838b87e323ffa2e0989a4))
; refinement kinding
;;; Fact-ids: Name FStar.PtrdiffT.int_to_t; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fsti(21,29-21,30); use=FStar.PtrdiffT.fst(31,4-31,12)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_bff94bf9db2838b87e323ffa2e0989a4 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bff94bf9db2838b87e323ffa2e0989a4 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bff94bf9db2838b87e323ffa2e0989a4))
  :named refinement_kinding_Tm_refine_bff94bf9db2838b87e323ffa2e0989a4))
; free var typing
;;; Fact-ids: Name FStar.PtrdiffT.int_to_t; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fst(31,4-31,12); use=FStar.PtrdiffT.fst(31,4-31,12)
  (forall ((@x0 Term))
   (! (implies
     (and
      ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fst(31,4-31,12)
      (Valid
       ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fst(31,4-31,12)
       (FStar.PtrdiffT.fits @x0))
      (HasType @x0 Prims.int))
     (HasType (FStar.PtrdiffT.int_to_t @x0) (Tm_refine_bff94bf9db2838b87e323ffa2e0989a4 @x0)))
    :pattern ((FStar.PtrdiffT.int_to_t @x0))
    :qid typing_FStar.PtrdiffT.int_to_t))
  :named typing_FStar.PtrdiffT.int_to_t))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.PtrdiffT.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.PtrdiffT.int_to_t (FStar.PtrdiffT.v x) == x ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ptrdiff_v_inj’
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
      (HasType @x0 (FStar.PtrdiffT.t Dummy_value))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(36,22-36,24)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.PtrdiffT.fsti(28,13-28,32); use=FStar.PtrdiffT.fst(36,22-36,24)
              (or
               label_2
               ;; def=FStar.PtrdiffT.fsti(28,13-28,32); use=FStar.PtrdiffT.fst(36,22-36,24)
               (= (FStar.PtrdiffT.int_to_t (FStar.PtrdiffT.v @x0)) @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(36,22-36,24)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(36,22-36,24)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(36,22-36,24)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(36,22-36,24)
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

; QUERY ID: (FStar.PtrdiffT.ptrdiff_v_inj, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.squash (Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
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
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: Prims.int) (_: Prims.squash (FStar.PtrdiffT.fits x)).
;   (* - Could not prove post-condition *) FStar.PtrdiffT.fits x
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.PtrdiffT.ptrdiff_int_to_t_inj’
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
   ;; def=FStar.PtrdiffT.fsti(31,0-35,25); use=FStar.PtrdiffT.fsti(31,0-35,25)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.int) (HasType @x1 (Prims.squash (FStar.PtrdiffT.fits @x0))))
      ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fsti(34,16-34,24)
      (or
       label_1
       ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fsti(34,16-34,24)
       (Valid
        ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fsti(34,16-34,24)
        (FStar.PtrdiffT.fits @x0))))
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

; QUERY ID: (FStar.PtrdiffT.ptrdiff_int_to_t_inj, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.PtrdiffT.ptrdiff_v_inj
;;; Fact-ids: Name FStar.PtrdiffT.ptrdiff_v_inj; Namespace FStar.PtrdiffT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.PtrdiffT.t Dummy_value))
     ;; def=FStar.PtrdiffT.fsti(28,13-28,32); use=FStar.PtrdiffT.fst(36,4-36,17)
     (= (FStar.PtrdiffT.int_to_t (FStar.PtrdiffT.v @x0)) @x0))
    :pattern ((FStar.PtrdiffT.v @x0))
    :qid lemma_FStar.PtrdiffT.ptrdiff_v_inj))
  :named lemma_FStar.PtrdiffT.ptrdiff_v_inj))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.PtrdiffT.fits x /\
;     (forall (pure_result: Prims.unit).
;         FStar.PtrdiffT.v (FStar.PtrdiffT.int_to_t x) == x ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ptrdiff_int_to_t_inj’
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
      (HasType @x0 Prims.int)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.PtrdiffT.fsti(33,14-33,20); use=FStar.PtrdiffT.fst(37,29-37,31)
          (Valid
           ;; def=FStar.PtrdiffT.fsti(33,14-33,20); use=FStar.PtrdiffT.fst(37,29-37,31)
           (FStar.PtrdiffT.fits @x0))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(37,29-37,31)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.PtrdiffT.fsti(34,13-34,32); use=FStar.PtrdiffT.fst(37,29-37,31)
              (or
               label_2
               ;; def=FStar.PtrdiffT.fsti(34,13-34,32); use=FStar.PtrdiffT.fst(37,29-37,31)
               (= (FStar.PtrdiffT.v (FStar.PtrdiffT.int_to_t @x0)) @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(37,29-37,31)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(37,29-37,31)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(37,29-37,31)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(37,29-37,31)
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

; QUERY ID: (FStar.PtrdiffT.ptrdiff_int_to_t_inj, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Int16.int_to_t (Term) Term)
(declare-fun FStar.Int16.t (Dummy_sort) Term)
(declare-fun FStar.Int16.v (Term) Term)
(declare-fun Tm_refine_3d5525dd50da96925771e0566aa2cb99 (Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Int16.t; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(27,8-27,9); use=FStar.Int16.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.Int16.t @u0)))
    :pattern ((FStar.Int16.t @u0))
    :qid constructor_distinct_FStar.Int16.t))
  :named constructor_distinct_FStar.Int16.t))
; haseq for Tm_refine_3d5525dd50da96925771e0566aa2cb99
;;; Fact-ids: Name FStar.Int16.int_to_t; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(33,32-33,33); use=FStar.Int16.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3d5525dd50da96925771e0566aa2cb99 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Int16.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_3d5525dd50da96925771e0566aa2cb99 @x0))))
    :qid haseqTm_refine_3d5525dd50da96925771e0566aa2cb99))
  :named haseqTm_refine_3d5525dd50da96925771e0566aa2cb99))
; Lemma: FStar.Int16.uv_inv
;;; Fact-ids: Name FStar.Int16.uv_inv; Namespace FStar.Int16
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int16.t Dummy_value))
     ;; def=FStar.Int16.fsti(38,11-38,32); use=FStar.Int16.fsti(38,11-38,32)
     (= (FStar.Int16.int_to_t (FStar.Int16.v @x0)) @x0))
    :pattern ((FStar.Int16.v @x0))
    :qid lemma_FStar.Int16.uv_inv))
  :named lemma_FStar.Int16.uv_inv))
; Lemma: FStar.Int16.vu_inv
;;; Fact-ids: Name FStar.Int16.vu_inv; Namespace FStar.Int16
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 16)))
     ;; def=FStar.Int16.fsti(42,11-42,32); use=FStar.Int16.fsti(42,11-42,32)
     (= (FStar.Int16.v (FStar.Int16.int_to_t @x0)) @x0))
    :pattern ((FStar.Int16.int_to_t @x0))
    :qid lemma_FStar.Int16.vu_inv))
  :named lemma_FStar.Int16.vu_inv))
; Lemma: FStar.PtrdiffT.ptrdiff_int_to_t_inj
;;; Fact-ids: Name FStar.PtrdiffT.ptrdiff_int_to_t_inj; Namespace FStar.PtrdiffT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (and
      (HasType @x0 Prims.int)
      ;; def=FStar.PtrdiffT.fsti(33,14-33,20); use=FStar.PtrdiffT.fst(37,4-37,24)
      (Valid
       ;; def=FStar.PtrdiffT.fsti(33,14-33,20); use=FStar.PtrdiffT.fst(37,4-37,24)
       (FStar.PtrdiffT.fits @x0)))
     ;; def=FStar.PtrdiffT.fsti(34,13-34,32); use=FStar.PtrdiffT.fst(37,4-37,24)
     (= (FStar.PtrdiffT.v (FStar.PtrdiffT.int_to_t @x0)) @x0))
    :pattern ((FStar.PtrdiffT.int_to_t @x0))
    :qid lemma_FStar.PtrdiffT.ptrdiff_int_to_t_inj))
  :named lemma_FStar.PtrdiffT.ptrdiff_int_to_t_inj))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int16.int_to_t; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(33,32-33,33); use=FStar.Int16.fsti(33,32-33,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3d5525dd50da96925771e0566aa2cb99 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int16.t Dummy_value))
      ;; def=FStar.Int16.fsti(35,21-35,28); use=FStar.Int16.fsti(35,21-35,28)
      (= (FStar.Int16.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3d5525dd50da96925771e0566aa2cb99 @x2)))
    :qid refinement_interpretation_Tm_refine_3d5525dd50da96925771e0566aa2cb99))
  :named refinement_interpretation_Tm_refine_3d5525dd50da96925771e0566aa2cb99))
; refinement kinding
;;; Fact-ids: Name FStar.Int16.int_to_t; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(33,32-33,33); use=FStar.Int16.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_3d5525dd50da96925771e0566aa2cb99 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_3d5525dd50da96925771e0566aa2cb99 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3d5525dd50da96925771e0566aa2cb99))
  :named refinement_kinding_Tm_refine_3d5525dd50da96925771e0566aa2cb99))
; free var typing
;;; Fact-ids: Name FStar.Int16.int_to_t; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(33,4-33,12); use=FStar.Int16.fsti(33,4-33,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 16)))
     (HasType (FStar.Int16.int_to_t @x0) (Tm_refine_3d5525dd50da96925771e0566aa2cb99 @x0)))
    :pattern ((FStar.Int16.int_to_t @x0))
    :qid typing_FStar.Int16.int_to_t))
  :named typing_FStar.Int16.int_to_t))
; free var typing
;;; Fact-ids: Name FStar.Int16.t; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(27,8-27,9); use=FStar.Int16.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Int16.t @u0) Prims.eqtype)
    :pattern ((FStar.Int16.t @u0))
    :qid typing_FStar.Int16.t))
  :named typing_FStar.Int16.t))
; free var typing
;;; Fact-ids: Name FStar.Int16.v; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(29,4-29,5); use=FStar.Int16.fsti(29,4-29,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int16.t Dummy_value))
     (HasType (FStar.Int16.v @x0) (FStar.Int.int_t (BoxInt 16))))
    :pattern ((FStar.Int16.v @x0))
    :qid typing_FStar.Int16.v))
  :named typing_FStar.Int16.v))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.Int16.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.PtrdiffT.t).
;     (forall (pure_result: FStar.PtrdiffT.t).
;         FStar.PtrdiffT.v pure_result == FStar.Int16.v x ==> p pure_result) ==>
;     FStar.PtrdiffT.fits (FStar.Int16.v x) /\
;     (forall (pure_result: FStar.PtrdiffT.t).
;         FStar.PtrdiffT.v pure_result == FStar.Int16.v x ==>
;         pure_result == FStar.PtrdiffT.int_to_t (FStar.Int16.v x) ==>
;         (forall (return_val: FStar.PtrdiffT.t). return_val == pure_result ==> p return_val))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mk’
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
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero (FStar.PtrdiffT.t Dummy_value)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(39,11-39,29)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 (FStar.PtrdiffT.t Dummy_value)))
              ;; def=FStar.PtrdiffT.fsti(44,21-44,35); use=FStar.PtrdiffT.fst(39,11-39,29)
              (or
               label_2
               ;; def=FStar.PtrdiffT.fsti(44,21-44,35); use=FStar.PtrdiffT.fst(39,11-39,29)
               (= (FStar.PtrdiffT.v @x2) (FStar.Int16.v @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(39,11-39,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(39,11-39,29)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(39,11-39,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(39,11-39,29)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.PtrdiffT.fst(39,11-39,29)
         (and
          ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fst(39,11-39,19)
          (or
           label_3
           ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fst(39,11-39,19)
           (Valid
            ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fst(39,11-39,19)
            (FStar.PtrdiffT.fits (FStar.Int16.v @x0))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(39,11-39,29)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.PtrdiffT.t Dummy_value))
              ;; def=FStar.PtrdiffT.fsti(23,21-23,29); use=FStar.PtrdiffT.fst(39,11-39,19)
              (= (FStar.PtrdiffT.v @x2) (FStar.Int16.v @x0))
              ;; def=FStar.PtrdiffT.fst(39,11-39,29); use=FStar.PtrdiffT.fst(39,11-39,29)
              (= @x2 (FStar.PtrdiffT.int_to_t (FStar.Int16.v @x0))))
             ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (FStar.PtrdiffT.t Dummy_value))
                 ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                 (= @x3 @x2))
                ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                (Valid
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (ApplyTT @x1 @x3)))
               :qid @query.4)))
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

; QUERY ID: (FStar.PtrdiffT.mk, 1)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero (FStar.PtrdiffT.t Dummy_value)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(39,11-39,29)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 (FStar.PtrdiffT.t Dummy_value)))
              ;; def=FStar.PtrdiffT.fsti(44,21-44,35); use=FStar.PtrdiffT.fst(39,11-39,29)
              (or
               label_2
               ;; def=FStar.PtrdiffT.fsti(44,21-44,35); use=FStar.PtrdiffT.fst(39,11-39,29)
               (= (FStar.PtrdiffT.v @x2) (FStar.Int16.v @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(39,11-39,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(39,11-39,29)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(39,11-39,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(39,11-39,29)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.PtrdiffT.fst(39,11-39,29)
         (and
          ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fst(39,11-39,19)
          (or
           label_3
           ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fst(39,11-39,19)
           (Valid
            ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fst(39,11-39,19)
            (FStar.PtrdiffT.fits (FStar.Int16.v @x0))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(39,11-39,29)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.PtrdiffT.t Dummy_value))
              ;; def=FStar.PtrdiffT.fsti(23,21-23,29); use=FStar.PtrdiffT.fst(39,11-39,19)
              (= (FStar.PtrdiffT.v @x2) (FStar.Int16.v @x0))
              ;; def=FStar.PtrdiffT.fst(39,11-39,29); use=FStar.PtrdiffT.fst(39,11-39,29)
              (= @x2 (FStar.PtrdiffT.int_to_t (FStar.Int16.v @x0))))
             ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (FStar.PtrdiffT.t Dummy_value))
                 ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                 (= @x3 @x2))
                ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                (Valid
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (ApplyTT @x1 @x3)))
               :qid @query.4)))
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

; QUERY ID: (FStar.PtrdiffT.mk, 1)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='4' ifuel='2'>
;;; Fact-ids: 
(assert
 (! (= MaxFuel (SFuel (SFuel (SFuel (SFuel ZFuel))))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero (FStar.PtrdiffT.t Dummy_value)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(39,11-39,29)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 (FStar.PtrdiffT.t Dummy_value)))
              ;; def=FStar.PtrdiffT.fsti(44,21-44,35); use=FStar.PtrdiffT.fst(39,11-39,29)
              (or
               label_2
               ;; def=FStar.PtrdiffT.fsti(44,21-44,35); use=FStar.PtrdiffT.fst(39,11-39,29)
               (= (FStar.PtrdiffT.v @x2) (FStar.Int16.v @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(39,11-39,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(39,11-39,29)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(39,11-39,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(39,11-39,29)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.PtrdiffT.fst(39,11-39,29)
         (and
          ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fst(39,11-39,19)
          (or
           label_3
           ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fst(39,11-39,19)
           (Valid
            ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fst(39,11-39,19)
            (FStar.PtrdiffT.fits (FStar.Int16.v @x0))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(39,11-39,29)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.PtrdiffT.t Dummy_value))
              ;; def=FStar.PtrdiffT.fsti(23,21-23,29); use=FStar.PtrdiffT.fst(39,11-39,19)
              (= (FStar.PtrdiffT.v @x2) (FStar.Int16.v @x0))
              ;; def=FStar.PtrdiffT.fst(39,11-39,29); use=FStar.PtrdiffT.fst(39,11-39,29)
              (= @x2 (FStar.PtrdiffT.int_to_t (FStar.Int16.v @x0))))
             ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (FStar.PtrdiffT.t Dummy_value))
                 ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                 (= @x3 @x2))
                ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                (Valid
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (ApplyTT @x1 @x3)))
               :qid @query.4)))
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

; QUERY ID: (FStar.PtrdiffT.mk, 1)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='8' ifuel='2'>
;;; Fact-ids: 
(assert
 (! (= MaxFuel (SFuel (SFuel (SFuel (SFuel (SFuel (SFuel (SFuel (SFuel ZFuel)))))))))
  :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (FStar.Int16.t Dummy_value))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero (FStar.PtrdiffT.t Dummy_value)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(39,11-39,29)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 (FStar.PtrdiffT.t Dummy_value)))
              ;; def=FStar.PtrdiffT.fsti(44,21-44,35); use=FStar.PtrdiffT.fst(39,11-39,29)
              (or
               label_2
               ;; def=FStar.PtrdiffT.fsti(44,21-44,35); use=FStar.PtrdiffT.fst(39,11-39,29)
               (= (FStar.PtrdiffT.v @x2) (FStar.Int16.v @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(39,11-39,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(39,11-39,29)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(39,11-39,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(39,11-39,29)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.PtrdiffT.fst(39,11-39,29)
         (and
          ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fst(39,11-39,19)
          (or
           label_3
           ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fst(39,11-39,19)
           (Valid
            ;; def=FStar.PtrdiffT.fsti(22,12-22,20); use=FStar.PtrdiffT.fst(39,11-39,19)
            (FStar.PtrdiffT.fits (FStar.Int16.v @x0))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(39,11-39,29)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.PtrdiffT.t Dummy_value))
              ;; def=FStar.PtrdiffT.fsti(23,21-23,29); use=FStar.PtrdiffT.fst(39,11-39,19)
              (= (FStar.PtrdiffT.v @x2) (FStar.Int16.v @x0))
              ;; def=FStar.PtrdiffT.fst(39,11-39,29); use=FStar.PtrdiffT.fst(39,11-39,29)
              (= @x2 (FStar.PtrdiffT.int_to_t (FStar.Int16.v @x0))))
             ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (FStar.PtrdiffT.t Dummy_value))
                 ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                 (= @x3 @x2))
                ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                (Valid
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (ApplyTT @x1 @x3)))
               :qid @query.4)))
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

; QUERY ID: (FStar.PtrdiffT.mk, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.PtrdiffT.mk (Term) Term)
(declare-fun Tm_refine_3e8aa34b67a026c2f40290386ad6fb6e (Term) Term)
; Equation for FStar.PtrdiffT.mk
;;; Fact-ids: Name FStar.PtrdiffT.mk; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fst(39,4-39,6); use=FStar.PtrdiffT.fst(39,4-39,6)
  (forall ((@x0 Term))
   (! (= (FStar.PtrdiffT.mk @x0) (FStar.PtrdiffT.int_to_t (FStar.Int16.v @x0)))
    :pattern ((FStar.PtrdiffT.mk @x0))
    :qid equation_FStar.PtrdiffT.mk))
  :named equation_FStar.PtrdiffT.mk))
; haseq for Tm_refine_3e8aa34b67a026c2f40290386ad6fb6e
;;; Fact-ids: Name FStar.PtrdiffT.mk; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fsti(42,25-42,26); use=FStar.PtrdiffT.fst(39,4-39,6)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3e8aa34b67a026c2f40290386ad6fb6e @x0)))
     (Valid (Prims.hasEq U_zero (FStar.PtrdiffT.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_3e8aa34b67a026c2f40290386ad6fb6e @x0))))
    :qid haseqTm_refine_3e8aa34b67a026c2f40290386ad6fb6e))
  :named haseqTm_refine_3e8aa34b67a026c2f40290386ad6fb6e))
; refinement_interpretation
;;; Fact-ids: Name FStar.PtrdiffT.mk; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fsti(42,25-42,26); use=FStar.PtrdiffT.fst(39,4-39,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3e8aa34b67a026c2f40290386ad6fb6e @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.PtrdiffT.t Dummy_value))
      ;; def=FStar.PtrdiffT.fsti(44,21-44,35); use=FStar.PtrdiffT.fst(39,4-39,6)
      (= (FStar.PtrdiffT.v @x1) (FStar.Int16.v @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3e8aa34b67a026c2f40290386ad6fb6e @x2)))
    :qid refinement_interpretation_Tm_refine_3e8aa34b67a026c2f40290386ad6fb6e))
  :named refinement_interpretation_Tm_refine_3e8aa34b67a026c2f40290386ad6fb6e))
; refinement kinding
;;; Fact-ids: Name FStar.PtrdiffT.mk; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fsti(42,25-42,26); use=FStar.PtrdiffT.fst(39,4-39,6)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_3e8aa34b67a026c2f40290386ad6fb6e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_3e8aa34b67a026c2f40290386ad6fb6e @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3e8aa34b67a026c2f40290386ad6fb6e))
  :named refinement_kinding_Tm_refine_3e8aa34b67a026c2f40290386ad6fb6e))
; free var typing
;;; Fact-ids: Name FStar.PtrdiffT.mk; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fst(39,4-39,6); use=FStar.PtrdiffT.fst(39,4-39,6)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int16.t Dummy_value))
     (HasType (FStar.PtrdiffT.mk @x0) (Tm_refine_3e8aa34b67a026c2f40290386ad6fb6e @x0)))
    :pattern ((FStar.PtrdiffT.mk @x0))
    :qid typing_FStar.PtrdiffT.mk))
  :named typing_FStar.PtrdiffT.mk))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (pure_result: FStar.PtrdiffT.t).
;   FStar.PtrdiffT.v pure_result == 0 ==>
;   FStar.PtrdiffT.mk (0s <: FStar.Int16.t) == pure_result ==>
;   FStar.PtrdiffT.v (FStar.PtrdiffT.mk (0s <: FStar.Int16.t)) == 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let zero’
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
   ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fsti(48,2-48,4)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.PtrdiffT.t Dummy_value))
       ;; def=FStar.PtrdiffT.fsti(44,21-44,35); use=FStar.PtrdiffT.fsti(48,2-48,4)
       (= (FStar.PtrdiffT.v @x0) (BoxInt 0))
       ;; def=FStar.PtrdiffT.fsti(47,11-48,7); use=FStar.PtrdiffT.fsti(47,11-48,7)
       (= (FStar.PtrdiffT.mk (FStar.Int16.int_to_t (BoxInt 0))) @x0))
      ;; def=FStar.PtrdiffT.fsti(47,30-47,49); use=FStar.PtrdiffT.fsti(48,2-48,7)
      (or
       label_1
       ;; def=FStar.PtrdiffT.fsti(47,30-47,49); use=FStar.PtrdiffT.fsti(48,2-48,7)
       (= (FStar.PtrdiffT.v (FStar.PtrdiffT.mk (FStar.Int16.int_to_t (BoxInt 0)))) (BoxInt 0))))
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

; QUERY ID: (FStar.PtrdiffT.zero, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Int.Cast.int64_to_uint64 (Term) Term)
; Constructor
(declare-fun FStar.SizeT.Sz (Term) Term)
; Projector
(declare-fun FStar.SizeT.Sz_@x (Term) Term)
(declare-fun FStar.SizeT.__proj__Sz__item__x (Term) Term)
(declare-fun FStar.SizeT.bound (Dummy_sort) Term)
(declare-fun FStar.SizeT.fits (Term) Term)
; Constructor
(declare-fun FStar.SizeT.t () Term)
(declare-fun FStar.SizeT.uint_to_t (Term) Term)
(declare-fun FStar.SizeT.v (Term) Term)
(declare-fun FStar.UInt.fits (Term Term) Term)
(declare-fun FStar.UInt.max_int (Term) Term)
(declare-fun FStar.UInt.min_int (Term) Term)
(declare-fun FStar.UInt.size (Term Term) Term)
(declare-fun FStar.UInt.uint_t (Term) Term)
(declare-fun FStar.UInt64.t (Dummy_sort) Term)
(declare-fun FStar.UInt64.uint_to_t (Term) Term)
(declare-fun FStar.UInt64.v (Term) Term)
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_Modulus (Term Term) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
(declare-fun Tm_refine_12289bfec6b7b6d49daf3d53fef8e372 (Term) Term)
(declare-fun Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 (Term) Term)
(declare-fun Tm_refine_7df43cb9feb536df62477b7b30ce1682 () Term)
(declare-fun Tm_refine_d31dc64f66418ea46750af0abf8cb278 (Term) Term)
(declare-fun Tm_refine_f13070840248fced9d9d60d77bdae3ec (Term) Term)
(declare-fun Tm_refine_f573a4c5e7fc1ceae6d417832eb909db () Term)
(declare-fun Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801 () Term)
; Discriminator definition
(define-fun is-FStar.SizeT.Sz ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 110) (= __@x0 (FStar.SizeT.Sz (FStar.SizeT.Sz_@x __@x0)))))
; Assumption: FStar.SizeT.t__uu___haseq
;;; Fact-ids: Name FStar.SizeT.t__uu___haseq; Namespace FStar.SizeT
(assert
 (! (Valid (Prims.hasEq U_zero FStar.SizeT.t)) :named assumption_FStar.SizeT.t__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(12,20-12,22); use=FStar.SizeT.fst(12,20-12,22)
  (forall ((@x0 Term))
   (! (= 110 (Term_constr_id (FStar.SizeT.Sz @x0)))
    :pattern ((FStar.SizeT.Sz @x0))
    :qid constructor_distinct_FStar.SizeT.Sz))
  :named constructor_distinct_FStar.SizeT.Sz))
; Constructor distinct
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! (= 103 (Term_constr_id FStar.SizeT.t)) :named constructor_distinct_FStar.SizeT.t))
; Constructor distinct
;;; Fact-ids: Name FStar.UInt64.t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(47,8-47,9); use=FStar.UInt64.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt64.t @u0)))
    :pattern ((FStar.UInt64.t @u0))
    :qid constructor_distinct_FStar.UInt64.t))
  :named constructor_distinct_FStar.UInt64.t))
; data constructor typing elim
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(12,20-12,22); use=FStar.SizeT.fst(12,20-12,22)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.SizeT.Sz @x1) FStar.SizeT.t)
     (HasTypeFuel @u0 @x1 Tm_refine_f573a4c5e7fc1ceae6d417832eb909db))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.SizeT.Sz @x1) FStar.SizeT.t))
    :qid data_elim_FStar.SizeT.Sz))
  :named data_elim_FStar.SizeT.Sz))
; data constructor typing intro
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(12,20-12,22); use=FStar.SizeT.fst(12,20-12,22)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_refine_f573a4c5e7fc1ceae6d417832eb909db)
     (HasTypeFuel @u0 (FStar.SizeT.Sz @x1) FStar.SizeT.t))
    :pattern ((HasTypeFuel @u0 (FStar.SizeT.Sz @x1) FStar.SizeT.t))
    :qid data_typing_intro_FStar.SizeT.Sz@tok))
  :named data_typing_intro_FStar.SizeT.Sz@tok))
; Equation for FStar.SizeT.fits
;;; Fact-ids: Name FStar.SizeT.fits; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(14,4-14,8); use=FStar.SizeT.fst(14,4-14,8)
  (forall ((@x0 Term))
   (! (=
     (FStar.SizeT.fits @x0)
     (Prims.l_and
      (Prims.l_and
       (Prims.eq2 U_zero Prims.bool (FStar.UInt.fits @x0 (BoxInt 64)) (BoxBool true))
       (Prims.b2t (Prims.op_LessThanOrEqual (BoxInt 0) @x0)))
      (Prims.b2t
       (Prims.op_LessThan @x0 (FStar.Ghost.reveal U_zero Prims.nat (FStar.SizeT.bound Dummy_value))))))
    :pattern ((FStar.SizeT.fits @x0))
    :qid defn_equation_FStar.SizeT.fits))
  :named defn_equation_FStar.SizeT.fits))
; Equation for FStar.Int.Cast.int64_to_uint64
;;; Fact-ids: Name FStar.Int.Cast.int64_to_uint64; Namespace FStar.Int.Cast
(assert
 (! ;; def=FStar.Int.Cast.fst(226,4-226,19); use=FStar.Int.Cast.fst(226,4-226,19)
  (forall ((@x0 Term))
   (! (=
     (FStar.Int.Cast.int64_to_uint64 @x0)
     (FStar.UInt64.uint_to_t (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 64)))))
    :pattern ((FStar.Int.Cast.int64_to_uint64 @x0))
    :qid equation_FStar.Int.Cast.int64_to_uint64))
  :named equation_FStar.Int.Cast.int64_to_uint64))
; Equation for FStar.SizeT.fits
;;; Fact-ids: Name FStar.SizeT.fits; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(14,4-14,8); use=FStar.SizeT.fst(14,4-14,8)
  (forall ((@x0 Term))
   (! (=
     (Valid (FStar.SizeT.fits @x0))
     ;; def=FStar.SizeT.fst(15,2-16,21); use=FStar.SizeT.fst(15,2-16,21)
     (and
      ;; def=FStar.SizeT.fst(15,2-15,33); use=FStar.SizeT.fst(15,2-15,33)
      (= (FStar.UInt.fits @x0 (BoxInt 64)) (BoxBool true))
      ;; def=FStar.SizeT.fst(16,2-16,8); use=FStar.SizeT.fst(16,2-16,8)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x0))
      ;; def=FStar.SizeT.fst(16,12-16,21); use=FStar.SizeT.fst(16,12-16,21)
      (<
       (BoxInt_proj_0 @x0)
       (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.nat (FStar.SizeT.bound Dummy_value))))))
    :pattern ((FStar.SizeT.fits @x0))
    :qid equation_FStar.SizeT.fits))
  :named equation_FStar.SizeT.fits))
; Equation for FStar.SizeT.v
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(22,4-22,5); use=FStar.SizeT.fst(22,4-22,5)
  (forall ((@x0 Term))
   (! (= (FStar.SizeT.v @x0) (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x0)))
    :pattern ((FStar.SizeT.v @x0))
    :qid equation_FStar.SizeT.v))
  :named equation_FStar.SizeT.v))
; Equation for FStar.UInt.fits
;;; Fact-ids: Name FStar.UInt.fits; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(48,4-48,8); use=FStar.UInt.fsti(48,4-48,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt.fits @x0 @x1)
     (Prims.op_AmpAmp
      (Prims.op_LessThanOrEqual (FStar.UInt.min_int @x1) @x0)
      (Prims.op_LessThanOrEqual @x0 (FStar.UInt.max_int @x1))))
    :pattern ((FStar.UInt.fits @x0 @x1))
    :qid equation_FStar.UInt.fits))
  :named equation_FStar.UInt.fits))
; Equation for FStar.UInt.max_int
;;; Fact-ids: Name FStar.UInt.max_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(45,4-45,11); use=FStar.UInt.fsti(45,4-45,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.max_int @x0) (Prims.op_Subtraction (Prims.pow2 @x0) (BoxInt 1)))
    :pattern ((FStar.UInt.max_int @x0))
    :qid equation_FStar.UInt.max_int))
  :named equation_FStar.UInt.max_int))
; Equation for FStar.UInt.min_int
;;; Fact-ids: Name FStar.UInt.min_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(46,4-46,11); use=FStar.UInt.fsti(46,4-46,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.min_int @x0) (BoxInt 0))
    :pattern ((FStar.UInt.min_int @x0))
    :qid equation_FStar.UInt.min_int))
  :named equation_FStar.UInt.min_int))
; Equation for FStar.UInt.size
;;; Fact-ids: Name FStar.UInt.size; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(49,4-49,8); use=FStar.UInt.fsti(49,4-49,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt.size @x0 @x1) (Prims.b2t (FStar.UInt.fits @x0 @x1)))
    :pattern ((FStar.UInt.size @x0 @x1))
    :qid equation_FStar.UInt.size))
  :named equation_FStar.UInt.size))
; Equation for FStar.UInt.uint_t
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,5-53,11); use=FStar.UInt.fsti(53,5-53,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.uint_t @x0) (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0))
    :pattern ((FStar.UInt.uint_t @x0))
    :qid equation_FStar.UInt.uint_t))
  :named equation_FStar.UInt.uint_t))
; Equation for Prims.nonzero
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (= Prims.nonzero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f) :named equation_Prims.nonzero))
; inversion axiom
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(12,5-12,6); use=FStar.SizeT.fst(12,5-12,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 FStar.SizeT.t) (is-FStar.SizeT.Sz @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.SizeT.t))
    :qid fuel_guarded_inversion_FStar.SizeT.t))
  :named fuel_guarded_inversion_FStar.SizeT.t))
; function token typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named function_token_typing_Prims.nonzero))
; haseq for Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; haseq for Tm_refine_12289bfec6b7b6d49daf3d53fef8e372
;;; Fact-ids: Name FStar.Int.Cast.int64_to_uint64; Namespace FStar.Int.Cast
(assert
 (! ;; def=FStar.Int.Cast.fst(225,36-225,74); use=FStar.Int.Cast.fst(226,4-226,19)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_12289bfec6b7b6d49daf3d53fef8e372 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_12289bfec6b7b6d49daf3d53fef8e372 @x0))))
    :qid haseqTm_refine_12289bfec6b7b6d49daf3d53fef8e372))
  :named haseqTm_refine_12289bfec6b7b6d49daf3d53fef8e372))
; haseq for Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0))))
    :qid haseqTm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
  :named haseqTm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
; haseq for Tm_refine_7df43cb9feb536df62477b7b30ce1682
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_7df43cb9feb536df62477b7b30ce1682))
; haseq for Tm_refine_d31dc64f66418ea46750af0abf8cb278
;;; Fact-ids: Name FStar.SizeT.uint_to_t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(38,30-38,31); use=FStar.SizeT.fst(26,4-26,13)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d31dc64f66418ea46750af0abf8cb278 @x0)))
     (Valid (Prims.hasEq U_zero FStar.SizeT.t)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d31dc64f66418ea46750af0abf8cb278 @x0))))
    :qid haseqTm_refine_d31dc64f66418ea46750af0abf8cb278))
  :named haseqTm_refine_d31dc64f66418ea46750af0abf8cb278))
; haseq for Tm_refine_f13070840248fced9d9d60d77bdae3ec
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0))))
    :qid haseqTm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named haseqTm_refine_f13070840248fced9d9d60d77bdae3ec))
; haseq for Tm_refine_f573a4c5e7fc1ceae6d417832eb909db
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f573a4c5e7fc1ceae6d417832eb909db))
   (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
  :named haseqTm_refine_f573a4c5e7fc1ceae6d417832eb909db))
; haseq for Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801
;;; Fact-ids: Name FStar.SizeT.bound; Namespace FStar.SizeT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801))
   (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero Prims.nat))))
  :named haseqTm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801))
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! (HasType FStar.SizeT.t Prims.eqtype) :named kinding_FStar.SizeT.t@tok))
; Lemma: FStar.SizeT.fits_at_least_16
;;; Fact-ids: Name FStar.SizeT.fits_at_least_16; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      ;; def=FStar.SizeT.fsti(23,14-23,20); use=FStar.SizeT.fst(20,4-20,20)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x0))
      ;; def=FStar.SizeT.fsti(23,24-23,35); use=FStar.SizeT.fst(20,4-20,20)
      (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 (Prims.pow2.fuel_instrumented ZFuel (BoxInt 16)))))
     ;; def=FStar.SizeT.fsti(24,13-24,19); use=FStar.SizeT.fst(20,4-20,20)
     (Valid
      ;; def=FStar.SizeT.fsti(24,13-24,19); use=FStar.SizeT.fst(20,4-20,20)
      (FStar.SizeT.fits @x0)))
    :pattern ((FStar.SizeT.fits @x0))
    :qid lemma_FStar.SizeT.fits_at_least_16))
  :named lemma_FStar.SizeT.fits_at_least_16))
; Lemma: FStar.SizeT.fits_lte
;;; Fact-ids: Name FStar.SizeT.fits_lte; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 Prims.nat)
      ;; def=FStar.SizeT.fsti(109,13-109,19); use=FStar.SizeT.fst(69,4-69,12)
      (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))
      ;; def=FStar.SizeT.fsti(109,23-109,29); use=FStar.SizeT.fst(69,4-69,12)
      (Valid
       ;; def=FStar.SizeT.fsti(109,23-109,29); use=FStar.SizeT.fst(69,4-69,12)
       (FStar.SizeT.fits @x1)))
     ;; def=FStar.SizeT.fsti(110,11-110,19); use=FStar.SizeT.fst(69,4-69,12)
     (Valid
      ;; def=FStar.SizeT.fsti(110,11-110,19); use=FStar.SizeT.fst(69,4-69,12)
      (FStar.SizeT.fits @x0)))
    :pattern ((FStar.SizeT.fits @x0) (FStar.SizeT.fits @x1))
    :qid lemma_FStar.SizeT.fits_lte))
  :named lemma_FStar.SizeT.fits_lte))
; Lemma: FStar.SizeT.fits_nonneg
;;; Fact-ids: Name FStar.SizeT.fits_nonneg; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (and
      (HasType @x0 Prims.int)
      ;; def=FStar.SizeT.fsti(14,20-14,26); use=FStar.SizeT.fst(18,4-18,15)
      (Valid
       ;; def=FStar.SizeT.fsti(14,20-14,26); use=FStar.SizeT.fst(18,4-18,15)
       (FStar.SizeT.fits @x0)))
     ;; def=FStar.SizeT.fsti(15,19-15,25); use=FStar.SizeT.fst(18,4-18,15)
     (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
    :pattern ((FStar.SizeT.fits @x0))
    :qid lemma_FStar.SizeT.fits_nonneg))
  :named lemma_FStar.SizeT.fits_nonneg))
; Lemma: FStar.SizeT.size_uint_to_t_inj
;;; Fact-ids: Name FStar.SizeT.size_uint_to_t_inj; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (and
      (HasType @x0 Prims.int)
      ;; def=FStar.SizeT.fsti(50,14-50,20); use=FStar.SizeT.fst(30,4-30,22)
      (Valid
       ;; def=FStar.SizeT.fsti(50,14-50,20); use=FStar.SizeT.fst(30,4-30,22)
       (FStar.SizeT.fits @x0)))
     ;; def=FStar.SizeT.fsti(51,13-51,33); use=FStar.SizeT.fst(30,4-30,22)
     (= (FStar.SizeT.v (FStar.SizeT.uint_to_t @x0)) @x0))
    :pattern ((FStar.SizeT.uint_to_t @x0))
    :qid lemma_FStar.SizeT.size_uint_to_t_inj))
  :named lemma_FStar.SizeT.size_uint_to_t_inj))
; Lemma: FStar.SizeT.size_v_inj
;;; Fact-ids: Name FStar.SizeT.size_v_inj; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.SizeT.t)
     ;; def=FStar.SizeT.fsti(45,13-45,33); use=FStar.SizeT.fst(29,4-29,14)
     (= (FStar.SizeT.uint_to_t (FStar.SizeT.v @x0)) @x0))
    :pattern ((FStar.SizeT.v @x0))
    :qid lemma_FStar.SizeT.size_v_inj))
  :named lemma_FStar.SizeT.size_v_inj))
; Lemma: FStar.UInt64.uv_inv
;;; Fact-ids: Name FStar.UInt64.uv_inv; Namespace FStar.UInt64
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt64.t Dummy_value))
     ;; def=FStar.UInt64.fsti(63,11-63,33); use=FStar.UInt64.fsti(63,11-63,33)
     (= (FStar.UInt64.uint_to_t (FStar.UInt64.v @x0)) @x0))
    :pattern ((FStar.UInt64.v @x0))
    :qid lemma_FStar.UInt64.uv_inv))
  :named lemma_FStar.UInt64.uv_inv))
; Lemma: FStar.UInt64.vu_inv
;;; Fact-ids: Name FStar.UInt64.vu_inv; Namespace FStar.UInt64
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
     ;; def=FStar.UInt64.fsti(68,11-68,33); use=FStar.UInt64.fsti(68,11-68,33)
     (= (FStar.UInt64.v (FStar.UInt64.uint_to_t @x0)) @x0))
    :pattern ((FStar.UInt64.uint_to_t @x0))
    :qid lemma_FStar.UInt64.vu_inv))
  :named lemma_FStar.UInt64.vu_inv))
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
;;; Fact-ids: Name Prims.op_Modulus; Namespace Prims
(assert
 (! ;; def=Prims.fst(659,4-659,14); use=Prims.fst(659,4-659,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (not (= (BoxInt_proj_0 @x1) 0))
     (= (Prims.op_Modulus @x0 @x1) (BoxInt (mod (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1)))))
    :pattern ((Prims.op_Modulus @x0 @x1))
    :qid primitive_Prims.op_Modulus))
  :named primitive_Prims.op_Modulus))
; Projector equation
;;; Fact-ids: Name FStar.SizeT.__proj__Sz__item__x; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(12,26-12,27); use=FStar.SizeT.fst(12,26-12,27)
  (forall ((@x0 Term))
   (! (= (FStar.SizeT.__proj__Sz__item__x @x0) (FStar.SizeT.Sz_@x @x0))
    :pattern ((FStar.SizeT.__proj__Sz__item__x @x0))
    :qid proj_equation_FStar.SizeT.Sz_@x))
  :named proj_equation_FStar.SizeT.Sz_@x))
; Projection inverse
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(12,20-12,22); use=FStar.SizeT.fst(12,20-12,22)
  (forall ((@x0 Term))
   (! (= (FStar.SizeT.Sz_@x (FStar.SizeT.Sz @x0)) @x0)
    :pattern ((FStar.SizeT.Sz @x0))
    :qid projection_inverse_FStar.SizeT.Sz_@x))
  :named projection_inverse_FStar.SizeT.Sz_@x))
; refinement_interpretation
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! ;; def=Prims.fst(648,15-648,29); use=Prims.fst(648,15-648,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(648,22-648,28); use=Prims.fst(648,22-648,28)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
    :qid refinement_interpretation_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
  :named refinement_interpretation_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int.Cast.int64_to_uint64; Namespace FStar.Int.Cast
(assert
 (! ;; def=FStar.Int.Cast.fst(225,36-225,74); use=FStar.Int.Cast.fst(226,4-226,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_12289bfec6b7b6d49daf3d53fef8e372 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.Int.Cast.fst(225,45-225,72); use=FStar.Int.Cast.fst(226,4-226,19)
      (= (FStar.UInt64.v @x1) (Prims.op_Modulus (FStar.Int64.v @x2) (Prims.pow2 (BoxInt 64))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_12289bfec6b7b6d49daf3d53fef8e372 @x2)))
    :qid refinement_interpretation_Tm_refine_12289bfec6b7b6d49daf3d53fef8e372))
  :named refinement_interpretation_Tm_refine_12289bfec6b7b6d49daf3d53fef8e372))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fsti(57,34-57,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(59,21-59,28); use=FStar.UInt64.fsti(59,21-59,28)
      (= (FStar.UInt64.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x2)))
    :qid refinement_interpretation_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
  :named refinement_interpretation_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(28,20-28,23); use=FStar.SizeT.fst(22,4-22,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fst(22,4-22,5)
      (Valid
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fst(22,4-22,5)
       (FStar.SizeT.fits @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_7df43cb9feb536df62477b7b30ce1682))
    :qid refinement_interpretation_Tm_refine_7df43cb9feb536df62477b7b30ce1682))
  :named refinement_interpretation_Tm_refine_7df43cb9feb536df62477b7b30ce1682))
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.uint_to_t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(38,30-38,31); use=FStar.SizeT.fst(26,4-26,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d31dc64f66418ea46750af0abf8cb278 @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.SizeT.t)
      ;; def=FStar.SizeT.fsti(40,21-40,29); use=FStar.SizeT.fst(26,4-26,13)
      (= (FStar.SizeT.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d31dc64f66418ea46750af0abf8cb278 @x2)))
    :qid refinement_interpretation_Tm_refine_d31dc64f66418ea46750af0abf8cb278))
  :named refinement_interpretation_Tm_refine_d31dc64f66418ea46750af0abf8cb278))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
      (Valid
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (FStar.UInt.size @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x2)))
    :qid refinement_interpretation_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named refinement_interpretation_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(12,25-12,54); use=FStar.SizeT.fst(12,25-12,54)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_f573a4c5e7fc1ceae6d417832eb909db)
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.SizeT.fst(12,36-12,51); use=FStar.SizeT.fst(12,36-12,51)
      (<
       (BoxInt_proj_0 (FStar.UInt64.v @x1))
       (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.nat (FStar.SizeT.bound Dummy_value))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f573a4c5e7fc1ceae6d417832eb909db))
    :qid refinement_interpretation_Tm_refine_f573a4c5e7fc1ceae6d417832eb909db))
  :named refinement_interpretation_Tm_refine_f573a4c5e7fc1ceae6d417832eb909db))
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.bound; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(10,12-10,41); use=FStar.SizeT.fst(10,12-10,41)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero Prims.nat))
      ;; def=FStar.SizeT.fst(10,27-10,39); use=FStar.SizeT.fst(10,27-10,39)
      (>=
       (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.nat @x1))
       (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801))
    :qid refinement_interpretation_Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801))
  :named refinement_interpretation_Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801))
; refinement kinding
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; refinement kinding
;;; Fact-ids: Name FStar.Int.Cast.int64_to_uint64; Namespace FStar.Int.Cast
(assert
 (! ;; def=FStar.Int.Cast.fst(225,36-225,74); use=FStar.Int.Cast.fst(226,4-226,19)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_12289bfec6b7b6d49daf3d53fef8e372 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_12289bfec6b7b6d49daf3d53fef8e372 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_12289bfec6b7b6d49daf3d53fef8e372))
  :named refinement_kinding_Tm_refine_12289bfec6b7b6d49daf3d53fef8e372))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
  :named refinement_kinding_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! (HasType Tm_refine_7df43cb9feb536df62477b7b30ce1682 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_7df43cb9feb536df62477b7b30ce1682))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.uint_to_t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(38,30-38,31); use=FStar.SizeT.fst(26,4-26,13)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_d31dc64f66418ea46750af0abf8cb278 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d31dc64f66418ea46750af0abf8cb278 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d31dc64f66418ea46750af0abf8cb278))
  :named refinement_kinding_Tm_refine_d31dc64f66418ea46750af0abf8cb278))
; refinement kinding
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! (HasType Tm_refine_f573a4c5e7fc1ceae6d417832eb909db (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f573a4c5e7fc1ceae6d417832eb909db))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.bound; Namespace FStar.SizeT
(assert
 (! (HasType Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801))
; subterm ordering
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(12,20-12,22); use=FStar.SizeT.fst(12,20-12,22)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.SizeT.Sz @x1) FStar.SizeT.t)
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.SizeT.Sz @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.SizeT.Sz @x1) FStar.SizeT.t))
    :qid subterm_ordering_FStar.SizeT.Sz))
  :named subterm_ordering_FStar.SizeT.Sz))
; free var typing
;;; Fact-ids: Name FStar.Int.Cast.int64_to_uint64; Namespace FStar.Int.Cast
(assert
 (! ;; def=FStar.Int.Cast.fst(226,4-226,19); use=FStar.Int.Cast.fst(226,4-226,19)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int64.t Dummy_value))
     (HasType (FStar.Int.Cast.int64_to_uint64 @x0) (Tm_refine_12289bfec6b7b6d49daf3d53fef8e372 @x0)))
    :pattern ((FStar.Int.Cast.int64_to_uint64 @x0))
    :qid typing_FStar.Int.Cast.int64_to_uint64))
  :named typing_FStar.Int.Cast.int64_to_uint64))
; free var typing
;;; Fact-ids: Name FStar.SizeT.__proj__Sz__item__x; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(12,26-12,27); use=FStar.SizeT.fst(12,26-12,27)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.SizeT.t)
     (HasType (FStar.SizeT.__proj__Sz__item__x @x0) Tm_refine_f573a4c5e7fc1ceae6d417832eb909db))
    :pattern ((FStar.SizeT.__proj__Sz__item__x @x0))
    :qid typing_FStar.SizeT.__proj__Sz__item__x))
  :named typing_FStar.SizeT.__proj__Sz__item__x))
; free var typing
;;; Fact-ids: Name FStar.SizeT.bound; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(10,4-10,9); use=FStar.SizeT.fst(10,4-10,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.SizeT.bound @u0) Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801)
    :pattern ((FStar.SizeT.bound @u0))
    :qid typing_FStar.SizeT.bound))
  :named typing_FStar.SizeT.bound))
; free var typing
;;; Fact-ids: Name FStar.SizeT.fits; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(14,4-14,8); use=FStar.SizeT.fst(14,4-14,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (FStar.SizeT.fits @x0) Prims.prop))
    :pattern ((FStar.SizeT.fits @x0))
    :qid typing_FStar.SizeT.fits))
  :named typing_FStar.SizeT.fits))
; free var typing
;;; Fact-ids: Name FStar.SizeT.uint_to_t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(26,4-26,13); use=FStar.SizeT.fst(26,4-26,13)
  (forall ((@x0 Term))
   (! (implies
     (and
      ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fst(26,4-26,13)
      (Valid
       ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fst(26,4-26,13)
       (FStar.SizeT.fits @x0))
      (HasType @x0 Prims.int))
     (HasType (FStar.SizeT.uint_to_t @x0) (Tm_refine_d31dc64f66418ea46750af0abf8cb278 @x0)))
    :pattern ((FStar.SizeT.uint_to_t @x0))
    :qid typing_FStar.SizeT.uint_to_t))
  :named typing_FStar.SizeT.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(22,4-22,5); use=FStar.SizeT.fst(22,4-22,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.SizeT.t)
     (HasType (FStar.SizeT.v @x0) Tm_refine_7df43cb9feb536df62477b7b30ce1682))
    :pattern ((FStar.SizeT.v @x0))
    :qid typing_FStar.SizeT.v))
  :named typing_FStar.SizeT.v))
; free var typing
;;; Fact-ids: Name FStar.UInt.fits; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(48,4-48,8); use=FStar.UInt.fsti(48,4-48,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nat))
     (HasType (FStar.UInt.fits @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt.fits @x0 @x1))
    :qid typing_FStar.UInt.fits))
  :named typing_FStar.UInt.fits))
; free var typing
;;; Fact-ids: Name FStar.UInt.max_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(45,4-45,11); use=FStar.UInt.fsti(45,4-45,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.max_int @x0) Prims.int))
    :pattern ((FStar.UInt.max_int @x0))
    :qid typing_FStar.UInt.max_int))
  :named typing_FStar.UInt.max_int))
; free var typing
;;; Fact-ids: Name FStar.UInt.min_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(46,4-46,11); use=FStar.UInt.fsti(46,4-46,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.min_int @x0) Prims.int))
    :pattern ((FStar.UInt.min_int @x0))
    :qid typing_FStar.UInt.min_int))
  :named typing_FStar.UInt.min_int))
; free var typing
;;; Fact-ids: Name FStar.UInt.size; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(49,4-49,8); use=FStar.UInt.fsti(49,4-49,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nat))
     (HasType (FStar.UInt.size @x0 @x1) Prims.prop))
    :pattern ((FStar.UInt.size @x0 @x1))
    :qid typing_FStar.UInt.size))
  :named typing_FStar.UInt.size))
; free var typing
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,5-53,11); use=FStar.UInt.fsti(53,5-53,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.uint_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.UInt.uint_t @x0))
    :qid typing_FStar.UInt.uint_t))
  :named typing_FStar.UInt.uint_t))
; free var typing
;;; Fact-ids: Name FStar.UInt64.t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(47,8-47,9); use=FStar.UInt64.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt64.t @u0) Prims.eqtype)
    :pattern ((FStar.UInt64.t @u0))
    :qid typing_FStar.UInt64.t))
  :named typing_FStar.UInt64.t))
; free var typing
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,4-57,13); use=FStar.UInt64.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
     (HasType (FStar.UInt64.uint_to_t @x0) (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0)))
    :pattern ((FStar.UInt64.uint_to_t @x0))
    :qid typing_FStar.UInt64.uint_to_t))
  :named typing_FStar.UInt64.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.UInt64.v; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(51,4-51,5); use=FStar.UInt64.fsti(51,4-51,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt64.t Dummy_value))
     (HasType (FStar.UInt64.v @x0) (FStar.UInt.uint_t (BoxInt 64))))
    :pattern ((FStar.UInt64.v @x0))
    :qid typing_FStar.UInt64.v))
  :named typing_FStar.UInt64.v))
; free var typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named typing_Prims.nonzero))
; free var typing
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_LessThan @x0 @x1) Prims.bool))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid typing_Prims.op_LessThan))
  :named typing_Prims.op_LessThan))
; free var typing
;;; Fact-ids: Name Prims.op_Modulus; Namespace Prims
(assert
 (! ;; def=Prims.fst(659,4-659,14); use=Prims.fst(659,4-659,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nonzero))
     (HasType (Prims.op_Modulus @x0 @x1) Prims.int))
    :pattern ((Prims.op_Modulus @x0 @x1))
    :qid typing_Prims.op_Modulus))
  :named typing_Prims.op_Modulus))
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
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PtrdiffT.fsti(52,22-52,37); use=FStar.PtrdiffT.fst(41,4-41,21)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567)
     (and
      (HasTypeFuel @u0 @x1 (FStar.PtrdiffT.t Dummy_value))
      ;; def=FStar.PtrdiffT.fsti(52,27-52,35); use=FStar.PtrdiffT.fst(41,4-41,21)
      (>= (BoxInt_proj_0 (FStar.PtrdiffT.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567))
    :qid refinement_interpretation_Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567))
  :named refinement_interpretation_Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567))
; haseq for Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567))
   (Valid (Prims.hasEq U_zero (FStar.PtrdiffT.t Dummy_value))))
  :named haseqTm_refine_b2ca36b5b680a6837d66d3c40a2bd567))

; Encoding query formula : forall (x: FStar.PtrdiffT.t{FStar.PtrdiffT.v x >= 0}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.SizeT.t).
;     (forall (pure_result: FStar.SizeT.t).
;         FStar.PtrdiffT.v x == FStar.SizeT.v pure_result ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.SizeT.bound > FStar.PtrdiffT.max_bound ==>
;         (FStar.UInt64.v (FStar.Int.Cast.int64_to_uint64 x) = FStar.Int64.v x % Prims.pow2 64 ==>
;           FStar.UInt64.v (FStar.Int.Cast.int64_to_uint64 x) < FStar.SizeT.bound) /\
;         (forall (return_val: x: FStar.UInt64.t{FStar.UInt64.v x < FStar.SizeT.bound}).
;             return_val == FStar.Int.Cast.int64_to_uint64 x ==>
;             (forall (any_result: FStar.SizeT.t).
;                 any_result == FStar.SizeT.Sz (FStar.Int.Cast.int64_to_uint64 x) ==>
;                 (forall (return_val: FStar.SizeT.t). return_val == any_result ==> p return_val))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ptrdifft_to_sizet’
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
      (HasType @x0 Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero FStar.SizeT.t))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(42,2-43,36)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 FStar.SizeT.t))
              ;; def=FStar.PtrdiffT.fsti(54,20-54,33); use=FStar.PtrdiffT.fst(42,2-43,36)
              (or
               label_2
               ;; def=FStar.PtrdiffT.fsti(54,20-54,33); use=FStar.PtrdiffT.fst(42,2-43,36)
               (= (FStar.PtrdiffT.v @x0) (FStar.SizeT.v @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(42,2-43,36)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(42,2-43,36)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(42,2-43,36)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(42,2-43,36)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(42,2-42,14)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Prims.unit)
             ;; def=FStar.PtrdiffT.fst(18,34-18,59); use=FStar.PtrdiffT.fst(42,2-42,14)
             (>
              (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.nat (FStar.SizeT.bound Dummy_value)))
              (BoxInt_proj_0
               (FStar.Ghost.reveal U_zero Prims.int (FStar.PtrdiffT.max_bound Dummy_value)))))
            ;; def=Prims.fst(427,77-427,89); use=FStar.PtrdiffT.fst(42,2-43,36)
            (and
             (implies
              ;; def=FStar.Int.Cast.fst(225,45-225,72); use=FStar.PtrdiffT.fst(43,14-43,36)
              (=
               (FStar.UInt64.v (FStar.Int.Cast.int64_to_uint64 @x0))
               (Prims.op_Modulus (FStar.Int64.v @x0) (Prims.pow2 (BoxInt 64))))
              ;; def=FStar.SizeT.fst(12,36-12,51); use=FStar.PtrdiffT.fst(43,14-43,36)
              (or
               label_3
               ;; def=FStar.SizeT.fst(12,36-12,51); use=FStar.PtrdiffT.fst(43,14-43,36)
               (<
                (BoxInt_proj_0 (FStar.UInt64.v (FStar.Int.Cast.int64_to_uint64 @x0)))
                (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.nat (FStar.SizeT.bound Dummy_value))))))
             ;; def=Prims.fst(322,2-322,58); use=FStar.PtrdiffT.fst(42,2-43,36)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 Tm_refine_f573a4c5e7fc1ceae6d417832eb909db)
                 ;; def=Prims.fst(322,26-322,41); use=FStar.PtrdiffT.fst(42,2-43,36)
                 (= @x3 (FStar.Int.Cast.int64_to_uint64 @x0)))
                ;; def=Prims.fst(419,66-419,102); use=FStar.PtrdiffT.fst(42,2-43,36)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 FStar.SizeT.t)
                    ;; def=FStar.PtrdiffT.fst(42,2-43,36); use=FStar.PtrdiffT.fst(42,2-43,36)
                    (= @x4 (FStar.SizeT.Sz (FStar.Int.Cast.int64_to_uint64 @x0))))
                   ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 FStar.SizeT.t)
                       ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                       (= @x5 @x4))
                      ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                      (Valid
                       ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                       (ApplyTT @x1 @x5)))
                     :qid @query.6)))
                  :qid @query.5)))
               :qid @query.4))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.PtrdiffT.ptrdifft_to_sizet, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Int64.add (Term Term) Term)
(declare-fun Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3 (Term Term) Term)
; haseq for Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3
;;; Fact-ids: Name FStar.Int64.add; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(53,27-53,28); use=FStar.Int64.fsti(53,27-53,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Int64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3 @x0 @x1))))
    :qid haseqTm_refine_cff33b8d55d1ab8b8408d67ea53401d3))
  :named haseqTm_refine_cff33b8d55d1ab8b8408d67ea53401d3))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int64.add; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(53,27-53,28); use=FStar.Int64.fsti(53,27-53,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int64.t Dummy_value))
      ;; def=FStar.Int64.fsti(55,21-55,36); use=FStar.Int64.fsti(55,21-55,36)
      (= (Prims.op_Addition (FStar.Int64.v @x2) (FStar.Int64.v @x3)) (FStar.Int64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3))
  :named refinement_interpretation_Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3))
; refinement kinding
;;; Fact-ids: Name FStar.Int64.add; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(53,27-53,28); use=FStar.Int64.fsti(53,27-53,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3))
  :named refinement_kinding_Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3))
; free var typing
;;; Fact-ids: Name FStar.Int64.add; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(53,4-53,7); use=FStar.Int64.fsti(53,4-53,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.Int64.fsti(54,12-54,32); use=FStar.Int64.fsti(54,12-54,32)
      (Valid
       ;; def=FStar.Int64.fsti(54,12-54,32); use=FStar.Int64.fsti(54,12-54,32)
       (FStar.Int.size (Prims.op_Addition (FStar.Int64.v @x0) (FStar.Int64.v @x1)) (BoxInt 64)))
      (HasType @x0 (FStar.Int64.t Dummy_value))
      (HasType @x1 (FStar.Int64.t Dummy_value)))
     (HasType (FStar.Int64.add @x0 @x1) (Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3 @x0 @x1)))
    :pattern ((FStar.Int64.add @x0 @x1))
    :qid typing_FStar.Int64.add))
  :named typing_FStar.Int64.add))
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.PtrdiffT.t) (y: FStar.PtrdiffT.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.PtrdiffT.t).
;     FStar.PtrdiffT.fits (FStar.PtrdiffT.v x + FStar.PtrdiffT.v y) /\
;     (forall (pure_result: FStar.PtrdiffT.t).
;         FStar.PtrdiffT.v pure_result == FStar.PtrdiffT.v x + FStar.PtrdiffT.v y ==> p pure_result) ==>
;     FStar.Int.size (FStar.Int64.v x + FStar.Int64.v y) 64 /\
;     (forall (pure_result: FStar.Int64.t).
;         FStar.Int64.v x + FStar.Int64.v y = FStar.Int64.v pure_result ==>
;         FStar.Int64.add x y == pure_result ==>
;         FStar.Int64.v (FStar.Int64.add x y) >= FStar.PtrdiffT.min_bound /\
;         FStar.Int64.v (FStar.Int64.add x y) <= FStar.PtrdiffT.max_bound /\
;         (forall (return_val: FStar.PtrdiffT.t).
;             return_val == FStar.Int64.add x y ==>
;             return_val == FStar.Int64.add x y ==>
;             (forall (return_val: FStar.PtrdiffT.t). return_val == return_val ==> p return_val)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let add’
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
      (and (HasType @x0 (FStar.PtrdiffT.t Dummy_value)) (HasType @x1 (FStar.PtrdiffT.t Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero (FStar.PtrdiffT.t Dummy_value)))
          ;; def=FStar.PtrdiffT.fsti(57,12-57,30); use=FStar.PtrdiffT.fst(45,14-45,25)
          (Valid
           ;; def=FStar.PtrdiffT.fsti(57,12-57,30); use=FStar.PtrdiffT.fst(45,14-45,25)
           (FStar.PtrdiffT.fits (Prims.op_Addition (FStar.PtrdiffT.v @x0) (FStar.PtrdiffT.v @x1))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(45,14-45,25)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 (FStar.PtrdiffT.t Dummy_value)))
              ;; def=FStar.PtrdiffT.fsti(58,21-58,37); use=FStar.PtrdiffT.fst(45,14-45,25)
              (or
               label_2
               ;; def=FStar.PtrdiffT.fsti(58,21-58,37); use=FStar.PtrdiffT.fst(45,14-45,25)
               (=
                (FStar.PtrdiffT.v @x3)
                (Prims.op_Addition (FStar.PtrdiffT.v @x0) (FStar.PtrdiffT.v @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(45,14-45,25)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(45,14-45,25)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(45,14-45,25)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(45,14-45,25)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.PtrdiffT.fst(45,18-45,21)
         (and
          ;; def=FStar.Int64.fsti(54,12-54,32); use=FStar.PtrdiffT.fst(45,18-45,21)
          (or
           label_3
           ;; def=FStar.Int64.fsti(54,12-54,32); use=FStar.PtrdiffT.fst(45,18-45,21)
           (Valid
            ;; def=FStar.Int64.fsti(54,12-54,32); use=FStar.PtrdiffT.fst(45,18-45,21)
            (FStar.Int.size (Prims.op_Addition (FStar.Int64.v @x0) (FStar.Int64.v @x1)) (BoxInt 64))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(45,18-45,21)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (FStar.Int64.t Dummy_value))
              ;; def=FStar.Int64.fsti(55,21-55,36); use=FStar.PtrdiffT.fst(45,18-45,21)
              (= (Prims.op_Addition (FStar.Int64.v @x0) (FStar.Int64.v @x1)) (FStar.Int64.v @x3))
              ;; def=FStar.PtrdiffT.fsti(56,24-56,25); use=FStar.PtrdiffT.fst(45,14-45,25)
              (= (FStar.Int64.add @x0 @x1) @x3))
             ;; def=Prims.fst(427,77-427,89); use=FStar.PtrdiffT.fst(45,14-45,25)
             (and
              ;; def=FStar.PtrdiffT.fst(20,16-20,36); use=FStar.PtrdiffT.fst(45,14-45,25)
              (or
               label_4
               ;; def=FStar.PtrdiffT.fst(20,16-20,36); use=FStar.PtrdiffT.fst(45,14-45,25)
               (>=
                (BoxInt_proj_0 (FStar.Int64.v (FStar.Int64.add @x0 @x1)))
                (BoxInt_proj_0
                 (FStar.Ghost.reveal U_zero Prims.int (FStar.PtrdiffT.min_bound Dummy_value)))))
              ;; def=FStar.PtrdiffT.fst(20,40-20,60); use=FStar.PtrdiffT.fst(45,14-45,25)
              (or
               label_5
               ;; def=FStar.PtrdiffT.fst(20,40-20,60); use=FStar.PtrdiffT.fst(45,14-45,25)
               (<=
                (BoxInt_proj_0 (FStar.Int64.v (FStar.Int64.add @x0 @x1)))
                (BoxInt_proj_0
                 (FStar.Ghost.reveal U_zero Prims.int (FStar.PtrdiffT.max_bound Dummy_value)))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.PtrdiffT.fst(45,14-45,25)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 (FStar.PtrdiffT.t Dummy_value))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.PtrdiffT.fst(45,14-45,25)
                  (= @x4 (FStar.Int64.add @x0 @x1))
                  ;; def=FStar.PtrdiffT.fst(45,14-45,25); use=FStar.PtrdiffT.fst(45,14-45,25)
                  (= @x4 (FStar.Int64.add @x0 @x1)))
                 ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 (FStar.PtrdiffT.t Dummy_value))
                     ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                     (= @x5 @x4))
                    ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                    (Valid
                     ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                     (ApplyTT @x2 @x5)))
                   :qid @query.5)))
                :qid @query.4))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.PtrdiffT.add, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567 () Term)
; haseq for Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567
;;; Fact-ids: Name FStar.PtrdiffT.ptrdifft_to_sizet; Namespace FStar.PtrdiffT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567))
   (Valid (Prims.hasEq U_zero (FStar.PtrdiffT.t Dummy_value))))
  :named haseqTm_refine_b2ca36b5b680a6837d66d3c40a2bd567))
; refinement_interpretation
;;; Fact-ids: Name FStar.PtrdiffT.ptrdifft_to_sizet; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fsti(52,22-52,37); use=FStar.PtrdiffT.fst(41,4-41,21)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567)
     (and
      (HasTypeFuel @u0 @x1 (FStar.PtrdiffT.t Dummy_value))
      ;; def=FStar.PtrdiffT.fsti(52,27-52,35); use=FStar.PtrdiffT.fst(41,4-41,21)
      (>= (BoxInt_proj_0 (FStar.PtrdiffT.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567))
    :qid refinement_interpretation_Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567))
  :named refinement_interpretation_Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567))
; refinement kinding
;;; Fact-ids: Name FStar.PtrdiffT.ptrdifft_to_sizet; Namespace FStar.PtrdiffT
(assert
 (! (HasType Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567))
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_6ae084591a21f7d4bed34f2acf042fb3 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_6ae084591a21f7d4bed34f2acf042fb3 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_6ae084591a21f7d4bed34f2acf042fb3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PtrdiffT.fsti(64,24-64,38); use=FStar.PtrdiffT.fsti(64,24-64,38)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_6ae084591a21f7d4bed34f2acf042fb3)
     (and
      (HasTypeFuel @u0 @x1 (FStar.PtrdiffT.t Dummy_value))
      ;; def=FStar.PtrdiffT.fsti(64,29-64,36); use=FStar.PtrdiffT.fsti(64,29-64,36)
      (> (BoxInt_proj_0 (FStar.PtrdiffT.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_6ae084591a21f7d4bed34f2acf042fb3))
    :qid refinement_interpretation_Tm_refine_6ae084591a21f7d4bed34f2acf042fb3))
  :named refinement_interpretation_Tm_refine_6ae084591a21f7d4bed34f2acf042fb3))
; haseq for Tm_refine_6ae084591a21f7d4bed34f2acf042fb3
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_6ae084591a21f7d4bed34f2acf042fb3))
   (Valid (Prims.hasEq U_zero (FStar.PtrdiffT.t Dummy_value))))
  :named haseqTm_refine_6ae084591a21f7d4bed34f2acf042fb3))
; Encoding query formula : forall (a: FStar.PtrdiffT.t{FStar.PtrdiffT.v a >= 0})
;   (b: FStar.PtrdiffT.t{FStar.PtrdiffT.v b > 0})
;   (c: FStar.PtrdiffT.t).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.int).
;     FStar.PtrdiffT.fits pure_result ==>
;     FStar.PtrdiffT.v a == pure_result ==>
;     (forall (pure_result: Prims.int).
;         FStar.PtrdiffT.fits pure_result ==>
;         FStar.PtrdiffT.v b == pure_result ==> FStar.PtrdiffT.v b <> 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.PtrdiffT.div’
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
   ;; def=FStar.PtrdiffT.fsti(64,0-66,37); use=FStar.PtrdiffT.fsti(64,0-66,37)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567)
       (HasType @x1 Tm_refine_6ae084591a21f7d4bed34f2acf042fb3)
       (HasType @x2 (FStar.PtrdiffT.t Dummy_value)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fsti(64,8-64,47)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 Prims.int)
          ;; def=FStar.PtrdiffT.fsti(18,21-18,27); use=FStar.PtrdiffT.fsti(64,8-64,47)
          (Valid
           ;; def=FStar.PtrdiffT.fsti(18,21-18,27); use=FStar.PtrdiffT.fsti(64,8-64,47)
           (FStar.PtrdiffT.fits @x3))
          ;; def=FStar.PtrdiffT.fsti(66,20-66,36); use=FStar.PtrdiffT.fsti(64,8-64,47)
          (= (FStar.PtrdiffT.v @x0) @x3))
         ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fsti(64,8-64,47)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.int)
             ;; def=FStar.PtrdiffT.fsti(18,21-18,27); use=FStar.PtrdiffT.fsti(64,8-64,47)
             (Valid
              ;; def=FStar.PtrdiffT.fsti(18,21-18,27); use=FStar.PtrdiffT.fsti(64,8-64,47)
              (FStar.PtrdiffT.fits @x4))
             ;; def=Prims.fst(665,24-665,31); use=FStar.PtrdiffT.fsti(64,8-64,47)
             (= (FStar.PtrdiffT.v @x1) @x4))
            ;; def=Prims.fst(648,22-648,28); use=FStar.PtrdiffT.fsti(66,26-66,29)
            (or
             label_1
             ;; def=Prims.fst(648,22-648,28); use=FStar.PtrdiffT.fsti(64,8-64,47)
             (not (= (FStar.PtrdiffT.v @x1) (BoxInt 0)))))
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

; QUERY ID: (FStar.PtrdiffT.div, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Int.op_Slash_Subtraction (Term Term) Term)
(declare-fun FStar.Int64.div (Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Tm_refine_1381ca999503dc0562b8f80c3a95ebc7 (Term Term) Term)
(declare-fun Tm_refine_628f456abb4ff7ec3d24a18ea94ac133 () Term)
; Equation for FStar.Int.op_Slash_Subtraction
;;; Fact-ids: Name FStar.Int.op_Slash_Subtraction; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(52,4-52,24); use=FStar.Int.fsti(52,4-52,24)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Int.op_Slash_Subtraction @x0 @x1)
     (let
       ((@lb2
         (Prims.op_BarBar
          (Prims.op_AmpAmp
           (Prims.op_GreaterThanOrEqual @x0 (BoxInt 0))
           (Prims.op_LessThan @x1 (BoxInt 0)))
          (Prims.op_AmpAmp
           (Prims.op_LessThan @x0 (BoxInt 0))
           (Prims.op_GreaterThanOrEqual @x1 (BoxInt 0))))))
      (ite
       (= @lb2 (BoxBool true))
       (Prims.op_Minus (Prims.op_Division (Prims.abs @x0) (Prims.abs @x1)))
       (Prims.op_Division (Prims.abs @x0) (Prims.abs @x1)))))
    :pattern ((FStar.Int.op_Slash_Subtraction @x0 @x1))
    :qid equation_FStar.Int.op_Slash_Subtraction))
  :named equation_FStar.Int.op_Slash_Subtraction))
; haseq for Tm_refine_1381ca999503dc0562b8f80c3a95ebc7
;;; Fact-ids: Name FStar.Int64.div; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(68,37-68,38); use=FStar.Int64.fsti(68,37-68,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1381ca999503dc0562b8f80c3a95ebc7 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Int64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1381ca999503dc0562b8f80c3a95ebc7 @x0 @x1))))
    :qid haseqTm_refine_1381ca999503dc0562b8f80c3a95ebc7))
  :named haseqTm_refine_1381ca999503dc0562b8f80c3a95ebc7))
; haseq for Tm_refine_628f456abb4ff7ec3d24a18ea94ac133
;;; Fact-ids: Name FStar.Int64.div; Namespace FStar.Int64
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_628f456abb4ff7ec3d24a18ea94ac133))
   (Valid (Prims.hasEq U_zero (FStar.Int64.t Dummy_value))))
  :named haseqTm_refine_628f456abb4ff7ec3d24a18ea94ac133))
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
;;; Fact-ids: Name Prims.op_Division; Namespace Prims
(assert
 (! ;; def=Prims.fst(665,4-665,15); use=Prims.fst(665,4-665,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (not (= (BoxInt_proj_0 @x1) 0))
     (= (Prims.op_Division @x0 @x1) (BoxInt (div (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1)))))
    :pattern ((Prims.op_Division @x0 @x1))
    :qid primitive_Prims.op_Division))
  :named primitive_Prims.op_Division))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int64.div; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(68,37-68,38); use=FStar.Int64.fsti(68,37-68,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1381ca999503dc0562b8f80c3a95ebc7 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int64.t Dummy_value))
      ;; def=FStar.Int64.fsti(71,21-71,37); use=FStar.Int64.fsti(71,21-71,37)
      (=
       (FStar.Int.op_Slash_Subtraction (FStar.Int64.v @x2) (FStar.Int64.v @x3))
       (FStar.Int64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1381ca999503dc0562b8f80c3a95ebc7 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_1381ca999503dc0562b8f80c3a95ebc7))
  :named refinement_interpretation_Tm_refine_1381ca999503dc0562b8f80c3a95ebc7))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int64.div; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(68,14-68,29); use=FStar.Int64.fsti(68,14-68,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_628f456abb4ff7ec3d24a18ea94ac133)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int64.t Dummy_value))
      ;; def=FStar.Int64.fsti(68,19-68,27); use=FStar.Int64.fsti(68,19-68,27)
      (not (= (FStar.Int64.v @x1) (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_628f456abb4ff7ec3d24a18ea94ac133))
    :qid refinement_interpretation_Tm_refine_628f456abb4ff7ec3d24a18ea94ac133))
  :named refinement_interpretation_Tm_refine_628f456abb4ff7ec3d24a18ea94ac133))
; refinement kinding
;;; Fact-ids: Name FStar.Int64.div; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(68,37-68,38); use=FStar.Int64.fsti(68,37-68,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_1381ca999503dc0562b8f80c3a95ebc7 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1381ca999503dc0562b8f80c3a95ebc7 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1381ca999503dc0562b8f80c3a95ebc7))
  :named refinement_kinding_Tm_refine_1381ca999503dc0562b8f80c3a95ebc7))
; refinement kinding
;;; Fact-ids: Name FStar.Int64.div; Namespace FStar.Int64
(assert
 (! (HasType Tm_refine_628f456abb4ff7ec3d24a18ea94ac133 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_628f456abb4ff7ec3d24a18ea94ac133))
; free var typing
;;; Fact-ids: Name FStar.Int.op_Slash_Subtraction; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(52,4-52,24); use=FStar.Int.fsti(52,4-52,24)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
     (HasType (FStar.Int.op_Slash_Subtraction @x0 @x1) Prims.int))
    :pattern ((FStar.Int.op_Slash_Subtraction @x0 @x1))
    :qid typing_FStar.Int.op_Slash_Subtraction))
  :named typing_FStar.Int.op_Slash_Subtraction))
; free var typing
;;; Fact-ids: Name FStar.Int64.div; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(68,4-68,7); use=FStar.Int64.fsti(68,4-68,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.Int64.fsti(70,12-70,33); use=FStar.Int64.fsti(70,12-70,33)
      (Valid
       ;; def=FStar.Int64.fsti(70,12-70,33); use=FStar.Int64.fsti(70,12-70,33)
       (FStar.Int.size
        (FStar.Int.op_Slash_Subtraction (FStar.Int64.v @x0) (FStar.Int64.v @x1))
        (BoxInt 64)))
      (HasType @x0 (FStar.Int64.t Dummy_value))
      (HasType @x1 Tm_refine_628f456abb4ff7ec3d24a18ea94ac133))
     (HasType (FStar.Int64.div @x0 @x1) (Tm_refine_1381ca999503dc0562b8f80c3a95ebc7 @x0 @x1)))
    :pattern ((FStar.Int64.div @x0 @x1))
    :qid typing_FStar.Int64.div))
  :named typing_FStar.Int64.div))
; free var typing
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.bool) (HasType @x1 Prims.bool))
     (HasType (Prims.op_BarBar @x0 @x1) Prims.bool))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid typing_Prims.op_BarBar))
  :named typing_Prims.op_BarBar))
; free var typing
;;; Fact-ids: Name Prims.op_Division; Namespace Prims
(assert
 (! ;; def=Prims.fst(665,4-665,15); use=Prims.fst(665,4-665,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nonzero))
     (HasType (Prims.op_Division @x0 @x1) Prims.int))
    :pattern ((Prims.op_Division @x0 @x1))
    :qid typing_Prims.op_Division))
  :named typing_Prims.op_Division))
(push) ;; push{1
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_6ae084591a21f7d4bed34f2acf042fb3 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_6ae084591a21f7d4bed34f2acf042fb3 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_6ae084591a21f7d4bed34f2acf042fb3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PtrdiffT.fsti(64,24-64,38); use=FStar.PtrdiffT.fst(47,4-47,7)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_6ae084591a21f7d4bed34f2acf042fb3)
     (and
      (HasTypeFuel @u0 @x1 (FStar.PtrdiffT.t Dummy_value))
      ;; def=FStar.PtrdiffT.fsti(64,29-64,36); use=FStar.PtrdiffT.fst(47,4-47,7)
      (> (BoxInt_proj_0 (FStar.PtrdiffT.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_6ae084591a21f7d4bed34f2acf042fb3))
    :qid refinement_interpretation_Tm_refine_6ae084591a21f7d4bed34f2acf042fb3))
  :named refinement_interpretation_Tm_refine_6ae084591a21f7d4bed34f2acf042fb3))
; haseq for Tm_refine_6ae084591a21f7d4bed34f2acf042fb3
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_6ae084591a21f7d4bed34f2acf042fb3))
   (Valid (Prims.hasEq U_zero (FStar.PtrdiffT.t Dummy_value))))
  :named haseqTm_refine_6ae084591a21f7d4bed34f2acf042fb3))

; Encoding query formula : forall (x: a: FStar.PtrdiffT.t{FStar.PtrdiffT.v a >= 0})
;   (y: b: FStar.PtrdiffT.t{FStar.PtrdiffT.v b > 0}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.PtrdiffT.t).
;     (forall (pure_result: FStar.PtrdiffT.t).
;         FStar.PtrdiffT.v x / FStar.PtrdiffT.v y == FStar.PtrdiffT.v pure_result ==> p pure_result) ==>
;     (forall (pure_result: Prims.int).
;         FStar.PtrdiffT.fits pure_result ==>
;         FStar.PtrdiffT.v x == pure_result ==>
;         FStar.PtrdiffT.v x >= 0 /\
;         (forall (return_val: Prims.nat).
;             return_val == FStar.PtrdiffT.v x ==>
;             FStar.PtrdiffT.v x == return_val ==>
;             (forall (pure_result: Prims.int).
;                 FStar.PtrdiffT.fits pure_result ==>
;                 FStar.PtrdiffT.v y == pure_result ==>
;                 FStar.PtrdiffT.v y > 0 /\
;                 (forall (return_val: Prims.pos).
;                     return_val == FStar.PtrdiffT.v y ==>
;                     FStar.PtrdiffT.v y == return_val ==>
;                     (forall (pure_result: Prims.unit).
;                         FStar.PtrdiffT.v x / FStar.PtrdiffT.v y <= FStar.PtrdiffT.v x ==>
;                         (FStar.Int64.v y >= FStar.PtrdiffT.min_bound /\
;                           FStar.Int64.v y <= FStar.PtrdiffT.max_bound /\ FStar.PtrdiffT.v y > 0 ==>
;                           FStar.Int64.v y <> 0) /\
;                         (forall (any_result: b: FStar.PtrdiffT.t{FStar.PtrdiffT.v b > 0}).
;                             y == any_result ==>
;                             FStar.Int.size (FStar.Int64.v x /- FStar.Int64.v y) 64 /\
;                             (forall (pure_result: FStar.Int64.t).
;                                 FStar.Int64.v x /- FStar.Int64.v y = FStar.Int64.v pure_result ==>
;                                 FStar.Int64.div x y == pure_result ==>
;                                 FStar.Int64.v (FStar.Int64.div x y) >= FStar.PtrdiffT.min_bound /\
;                                 FStar.Int64.v (FStar.Int64.div x y) <= FStar.PtrdiffT.max_bound /\
;                                 (forall (return_val: FStar.PtrdiffT.t).
;                                     return_val == FStar.Int64.div x y ==>
;                                     return_val == FStar.Int64.div x y ==>
;                                     (forall (return_val: FStar.PtrdiffT.t).
;                                         return_val == return_val ==> p return_val)))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let div’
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
       (HasType @x0 Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567)
       (HasType @x1 Tm_refine_6ae084591a21f7d4bed34f2acf042fb3))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero (FStar.PtrdiffT.t Dummy_value)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(48,2-49,13)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 (FStar.PtrdiffT.t Dummy_value)))
              ;; def=FStar.PtrdiffT.fsti(66,20-66,36); use=FStar.PtrdiffT.fst(48,2-49,13)
              (or
               label_2
               ;; def=FStar.PtrdiffT.fsti(66,20-66,36); use=FStar.PtrdiffT.fst(48,2-49,13)
               (=
                (Prims.op_Division (FStar.PtrdiffT.v @x0) (FStar.PtrdiffT.v @x1))
                (FStar.PtrdiffT.v @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(48,2-49,13)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(48,2-49,13)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(48,2-49,13)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(48,2-49,13)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(48,35-48,36)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.int)
             ;; def=FStar.PtrdiffT.fsti(18,21-18,27); use=FStar.PtrdiffT.fst(48,35-48,36)
             (Valid
              ;; def=FStar.PtrdiffT.fsti(18,21-18,27); use=FStar.PtrdiffT.fst(48,35-48,36)
              (FStar.PtrdiffT.fits @x3))
             ;; def=FStar.Math.Lib.fst(33,24-33,27); use=FStar.PtrdiffT.fst(48,17-48,39)
             (= (FStar.PtrdiffT.v @x0) @x3))
            ;; def=Prims.fst(427,77-427,89); use=FStar.PtrdiffT.fst(48,2-49,13)
            (and
             ;; def=Prims.fst(642,18-642,24); use=FStar.PtrdiffT.fst(48,34-48,39)
             (or
              label_3
              ;; def=Prims.fst(642,18-642,24); use=FStar.PtrdiffT.fst(48,34-48,39)
              (>= (BoxInt_proj_0 (FStar.PtrdiffT.v @x0)) (BoxInt_proj_0 (BoxInt 0))))
             ;; def=Prims.fst(322,2-322,58); use=FStar.PtrdiffT.fst(48,2-49,13)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Prims.nat)
                 ;; def=Prims.fst(322,26-322,41); use=FStar.PtrdiffT.fst(48,2-49,13)
                 (= @x4 (FStar.PtrdiffT.v @x0))
                 ;; def=FStar.Math.Lib.fst(33,22-33,23); use=FStar.PtrdiffT.fst(48,2-49,13)
                 (= (FStar.PtrdiffT.v @x0) @x4))
                ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(48,41-48,42)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 Prims.int)
                    ;; def=FStar.PtrdiffT.fsti(18,21-18,27); use=FStar.PtrdiffT.fst(48,41-48,42)
                    (Valid
                     ;; def=FStar.PtrdiffT.fsti(18,21-18,27); use=FStar.PtrdiffT.fst(48,41-48,42)
                     (FStar.PtrdiffT.fits @x5))
                    ;; def=FStar.Math.Lib.fst(33,33-33,36); use=FStar.PtrdiffT.fst(48,17-48,45)
                    (= (FStar.PtrdiffT.v @x1) @x5))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.PtrdiffT.fst(48,2-49,13)
                   (and
                    ;; def=Prims.fst(645,18-645,23); use=FStar.PtrdiffT.fst(48,40-48,45)
                    (or
                     label_4
                     ;; def=Prims.fst(645,18-645,23); use=FStar.PtrdiffT.fst(48,40-48,45)
                     (> (BoxInt_proj_0 (FStar.PtrdiffT.v @x1)) (BoxInt_proj_0 (BoxInt 0))))
                    ;; def=Prims.fst(322,2-322,58); use=FStar.PtrdiffT.fst(48,2-49,13)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 Prims.pos)
                        ;; def=Prims.fst(322,26-322,41); use=FStar.PtrdiffT.fst(48,2-49,13)
                        (= @x6 (FStar.PtrdiffT.v @x1))
                        ;; def=FStar.Math.Lib.fst(33,31-33,32); use=FStar.PtrdiffT.fst(48,2-49,13)
                        (= (FStar.PtrdiffT.v @x1) @x6))
                       ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(48,17-48,33)
                       (forall ((@x7 Term))
                        (! (implies
                          (and
                           (HasType @x7 Prims.unit)
                           ;; def=FStar.Math.Lib.fst(33,46-33,58); use=FStar.PtrdiffT.fst(48,17-48,33)
                           (<=
                            (BoxInt_proj_0
                             (Prims.op_Division (FStar.PtrdiffT.v @x0) (FStar.PtrdiffT.v @x1)))
                            (BoxInt_proj_0 (FStar.PtrdiffT.v @x0))))
                          ;; def=Prims.fst(427,77-427,89); use=FStar.PtrdiffT.fst(48,2-49,13)
                          (and
                           (implies
                            ;; def=FStar.PtrdiffT.fsti(64,29-64,36); use=FStar.PtrdiffT.fst(49,12-49,13)
                            (and
                             ;; def=FStar.PtrdiffT.fst(20,16-20,36); use=FStar.PtrdiffT.fst(49,12-49,13)
                             (>=
                              (BoxInt_proj_0 (FStar.Int64.v @x1))
                              (BoxInt_proj_0
                               (FStar.Ghost.reveal
                                U_zero
                                Prims.int
                                (FStar.PtrdiffT.min_bound Dummy_value))))
                             ;; def=FStar.PtrdiffT.fst(20,40-20,60); use=FStar.PtrdiffT.fst(49,12-49,13)
                             (<=
                              (BoxInt_proj_0 (FStar.Int64.v @x1))
                              (BoxInt_proj_0
                               (FStar.Ghost.reveal
                                U_zero
                                Prims.int
                                (FStar.PtrdiffT.max_bound Dummy_value))))
                             ;; def=FStar.PtrdiffT.fsti(64,29-64,36); use=FStar.PtrdiffT.fst(49,12-49,13)
                             (> (BoxInt_proj_0 (FStar.PtrdiffT.v @x1)) (BoxInt_proj_0 (BoxInt 0))))
                            ;; def=FStar.Int64.fsti(68,19-68,27); use=FStar.PtrdiffT.fst(49,12-49,13)
                            (or
                             label_5
                             ;; def=FStar.Int64.fsti(68,19-68,27); use=FStar.PtrdiffT.fst(49,12-49,13)
                             (not (= (FStar.Int64.v @x1) (BoxInt 0)))))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.PtrdiffT.fst(48,2-49,13)
                           (forall ((@x8 Term))
                            (! (implies
                              (and
                               (HasType @x8 Tm_refine_6ae084591a21f7d4bed34f2acf042fb3)
                               ;; def=FStar.Int64.fsti(68,15-68,16); use=FStar.PtrdiffT.fst(48,2-49,13)
                               (= @x1 @x8))
                              ;; def=Prims.fst(409,29-409,97); use=FStar.PtrdiffT.fst(49,6-49,9)
                              (and
                               ;; def=FStar.Int64.fsti(70,12-70,33); use=FStar.PtrdiffT.fst(49,6-49,9)
                               (or
                                label_6
                                ;; def=FStar.Int64.fsti(70,12-70,33); use=FStar.PtrdiffT.fst(49,6-49,9)
                                (Valid
                                 ;; def=FStar.Int64.fsti(70,12-70,33); use=FStar.PtrdiffT.fst(49,6-49,9)
                                 (FStar.Int.size
                                  (FStar.Int.op_Slash_Subtraction
                                   (FStar.Int64.v @x0)
                                   (FStar.Int64.v @x1))
                                  (BoxInt 64))))
                               ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(49,6-49,9)
                               (forall ((@x9 Term))
                                (! (implies
                                  (and
                                   (HasType @x9 (FStar.Int64.t Dummy_value))
                                   ;; def=FStar.Int64.fsti(71,21-71,37); use=FStar.PtrdiffT.fst(49,6-49,9)
                                   (=
                                    (FStar.Int.op_Slash_Subtraction
                                     (FStar.Int64.v @x0)
                                     (FStar.Int64.v @x1))
                                    (FStar.Int64.v @x9))
                                   ;; def=FStar.PtrdiffT.fsti(64,46-64,47); use=FStar.PtrdiffT.fst(48,2-49,13)
                                   (= (FStar.Int64.div @x0 @x1) @x9))
                                  ;; def=Prims.fst(427,77-427,89); use=FStar.PtrdiffT.fst(48,2-49,13)
                                  (and
                                   ;; def=FStar.PtrdiffT.fst(20,16-20,36); use=FStar.PtrdiffT.fst(49,2-49,13)
                                   (or
                                    label_7
                                    ;; def=FStar.PtrdiffT.fst(20,16-20,36); use=FStar.PtrdiffT.fst(49,2-49,13)
                                    (>=
                                     (BoxInt_proj_0 (FStar.Int64.v (FStar.Int64.div @x0 @x1)))
                                     (BoxInt_proj_0
                                      (FStar.Ghost.reveal
                                       U_zero
                                       Prims.int
                                       (FStar.PtrdiffT.min_bound Dummy_value)))))
                                   ;; def=FStar.PtrdiffT.fst(20,40-20,60); use=FStar.PtrdiffT.fst(49,2-49,13)
                                   (or
                                    label_8
                                    ;; def=FStar.PtrdiffT.fst(20,40-20,60); use=FStar.PtrdiffT.fst(49,2-49,13)
                                    (<=
                                     (BoxInt_proj_0 (FStar.Int64.v (FStar.Int64.div @x0 @x1)))
                                     (BoxInt_proj_0
                                      (FStar.Ghost.reveal
                                       U_zero
                                       Prims.int
                                       (FStar.PtrdiffT.max_bound Dummy_value)))))
                                   ;; def=Prims.fst(322,2-322,58); use=FStar.PtrdiffT.fst(48,2-49,13)
                                   (forall ((@x10 Term))
                                    (! (implies
                                      (and
                                       (HasType @x10 (FStar.PtrdiffT.t Dummy_value))
                                       ;; def=Prims.fst(322,26-322,41); use=FStar.PtrdiffT.fst(48,2-49,13)
                                       (= @x10 (FStar.Int64.div @x0 @x1))
                                       ;; def=FStar.PtrdiffT.fst(48,2-49,13); use=FStar.PtrdiffT.fst(48,2-49,13)
                                       (= @x10 (FStar.Int64.div @x0 @x1)))
                                      ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                      (forall ((@x11 Term))
                                       (! (implies
                                         (and
                                          (HasType @x11 (FStar.PtrdiffT.t Dummy_value))
                                          ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                          (= @x11 @x10))
                                         ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                         (Valid
                                          ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                          (ApplyTT @x2 @x11)))
                                        :qid @query.11)))
                                     :qid @query.10))))
                                 :qid @query.9))))
                             :qid @query.8))))
                         :qid @query.7)))
                      :qid @query.6))))
                  :qid @query.5)))
               :qid @query.4))))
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

; QUERY ID: (FStar.PtrdiffT.div, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_ac60b3a483ff3158afbeff9eb077e91b () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_ac60b3a483ff3158afbeff9eb077e91b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_ac60b3a483ff3158afbeff9eb077e91b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PtrdiffT.fsti(70,29-70,54); use=FStar.PtrdiffT.fsti(70,29-70,54)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_ac60b3a483ff3158afbeff9eb077e91b)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.PtrdiffT.fsti(70,36-70,42); use=FStar.PtrdiffT.fsti(70,36-70,42)
      (Valid
       ;; def=FStar.PtrdiffT.fsti(70,36-70,42); use=FStar.PtrdiffT.fsti(70,36-70,42)
       (FStar.PtrdiffT.fits @x1))
      ;; def=FStar.PtrdiffT.fsti(70,46-70,52); use=FStar.PtrdiffT.fsti(70,46-70,52)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_ac60b3a483ff3158afbeff9eb077e91b))
    :qid refinement_interpretation_Tm_refine_ac60b3a483ff3158afbeff9eb077e91b))
  :named refinement_interpretation_Tm_refine_ac60b3a483ff3158afbeff9eb077e91b))
; haseq for Tm_refine_ac60b3a483ff3158afbeff9eb077e91b
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_ac60b3a483ff3158afbeff9eb077e91b))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_ac60b3a483ff3158afbeff9eb077e91b))

; Encoding query formula : forall (a: Prims.int{FStar.PtrdiffT.fits a}) (b: Prims.int{FStar.PtrdiffT.fits b /\ b <> 0}).
;   (* - Could not prove post-condition *)
;   (FStar.PtrdiffT.fits b /\ b <> 0 ==> b <> 0) /\
;   (forall (any_result: b: Prims.int{FStar.PtrdiffT.fits b /\ b <> 0}).
;       b == any_result ==>
;       (forall (any_result: Prims.int).
;           a / b == any_result ==>
;           (forall (any_result: Prims.int).
;               a / b * b == any_result ==>
;               (forall (any_result: Prims.int).
;                   a - a / b * b == any_result ==>
;                   Prims.abs any_result < Prims.abs b /\ FStar.PtrdiffT.fits b))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mod_spec’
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
       (HasType @x0 Tm_refine_6b07a7df7c7c19089ed2c63d6620b5f0)
       (HasType @x1 Tm_refine_ac60b3a483ff3158afbeff9eb077e91b))
      ;; def=Prims.fst(427,77-427,89); use=FStar.PtrdiffT.fsti(70,79-73,5)
      (and
       (implies
        ;; def=FStar.PtrdiffT.fsti(70,36-70,52); use=FStar.PtrdiffT.fsti(71,20-71,21)
        (and
         ;; def=FStar.PtrdiffT.fsti(70,36-70,42); use=FStar.PtrdiffT.fsti(71,20-71,21)
         (Valid
          ;; def=FStar.PtrdiffT.fsti(70,36-70,42); use=FStar.PtrdiffT.fsti(71,20-71,21)
          (FStar.PtrdiffT.fits @x1))
         ;; def=FStar.PtrdiffT.fsti(70,46-70,52); use=FStar.PtrdiffT.fsti(71,20-71,21)
         (not (= @x1 (BoxInt 0))))
        ;; def=Prims.fst(648,22-648,28); use=FStar.PtrdiffT.fsti(71,20-71,21)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.PtrdiffT.fsti(71,20-71,21)
         (not (= @x1 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.PtrdiffT.fsti(70,79-73,5)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Tm_refine_ac60b3a483ff3158afbeff9eb077e91b)
           ;; def=FStar.PtrdiffT.fsti(70,79-73,5); use=FStar.PtrdiffT.fsti(70,79-73,5)
           (= @x1 @x2))
          ;; def=Prims.fst(419,66-419,102); use=FStar.PtrdiffT.fsti(70,79-73,5)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.int)
              ;; def=FStar.PtrdiffT.fsti(70,79-73,5); use=FStar.PtrdiffT.fsti(70,79-73,5)
              (= (Prims.op_Division @x0 @x1) @x3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.PtrdiffT.fsti(70,79-73,5)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Prims.int)
                 ;; def=FStar.PtrdiffT.fsti(70,79-73,5); use=FStar.PtrdiffT.fsti(70,79-73,5)
                 (= (Prims.op_Star (Prims.op_Division @x0 @x1) @x1) @x4))
                ;; def=Prims.fst(419,66-419,102); use=FStar.PtrdiffT.fsti(70,79-73,5)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 Prims.int)
                    ;; def=FStar.PtrdiffT.fsti(71,6-71,27); use=FStar.PtrdiffT.fsti(71,6-71,27)
                    (=
                     (Prims.op_Subtraction @x0 (Prims.op_Star (Prims.op_Division @x0 @x1) @x1))
                     @x5))
                   ;; def=FStar.PtrdiffT.fsti(11,12-11,37); use=FStar.PtrdiffT.fsti(72,2-72,9)
                   (and
                    ;; def=FStar.PtrdiffT.fsti(11,13-11,26); use=FStar.PtrdiffT.fsti(72,2-72,9)
                    (or
                     label_2
                     ;; def=FStar.PtrdiffT.fsti(11,13-11,26); use=FStar.PtrdiffT.fsti(72,2-72,9)
                     (< (BoxInt_proj_0 (Prims.abs @x5)) (BoxInt_proj_0 (Prims.abs @x1))))
                    ;; def=FStar.PtrdiffT.fsti(11,30-11,36); use=FStar.PtrdiffT.fsti(72,2-72,9)
                    (or
                     label_3
                     ;; def=FStar.PtrdiffT.fsti(11,30-11,36); use=FStar.PtrdiffT.fsti(72,2-72,9)
                     (Valid
                      ;; def=FStar.PtrdiffT.fsti(11,30-11,36); use=FStar.PtrdiffT.fsti(72,2-72,9)
                      (FStar.PtrdiffT.fits @x1)))))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))))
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

; QUERY ID: (FStar.PtrdiffT.mod_spec, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_6ae084591a21f7d4bed34f2acf042fb3 () Term)
; haseq for Tm_refine_6ae084591a21f7d4bed34f2acf042fb3
;;; Fact-ids: Name FStar.PtrdiffT.div; Namespace FStar.PtrdiffT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_6ae084591a21f7d4bed34f2acf042fb3))
   (Valid (Prims.hasEq U_zero (FStar.PtrdiffT.t Dummy_value))))
  :named haseqTm_refine_6ae084591a21f7d4bed34f2acf042fb3))
; refinement_interpretation
;;; Fact-ids: Name FStar.PtrdiffT.div; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fsti(64,24-64,38); use=FStar.PtrdiffT.fst(47,4-47,7)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_6ae084591a21f7d4bed34f2acf042fb3)
     (and
      (HasTypeFuel @u0 @x1 (FStar.PtrdiffT.t Dummy_value))
      ;; def=FStar.PtrdiffT.fsti(64,29-64,36); use=FStar.PtrdiffT.fst(47,4-47,7)
      (> (BoxInt_proj_0 (FStar.PtrdiffT.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_6ae084591a21f7d4bed34f2acf042fb3))
    :qid refinement_interpretation_Tm_refine_6ae084591a21f7d4bed34f2acf042fb3))
  :named refinement_interpretation_Tm_refine_6ae084591a21f7d4bed34f2acf042fb3))
; refinement kinding
;;; Fact-ids: Name FStar.PtrdiffT.div; Namespace FStar.PtrdiffT
(assert
 (! (HasType Tm_refine_6ae084591a21f7d4bed34f2acf042fb3 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_6ae084591a21f7d4bed34f2acf042fb3))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (a: FStar.PtrdiffT.t{FStar.PtrdiffT.v a >= 0})
;   (b: FStar.PtrdiffT.t{FStar.PtrdiffT.v b > 0})
;   (c: FStar.PtrdiffT.t).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.int).
;     FStar.PtrdiffT.fits pure_result ==>
;     FStar.PtrdiffT.v a == pure_result ==>
;     FStar.PtrdiffT.fits (FStar.PtrdiffT.v a) /\
;     (forall (return_val: a: Prims.int{FStar.PtrdiffT.fits a}).
;         return_val == FStar.PtrdiffT.v a ==>
;         FStar.PtrdiffT.v a == return_val ==>
;         (forall (pure_result: Prims.int).
;             FStar.PtrdiffT.fits pure_result ==>
;             FStar.PtrdiffT.v b == pure_result ==>
;             FStar.PtrdiffT.fits (FStar.PtrdiffT.v b) /\ FStar.PtrdiffT.v b <> 0))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.PtrdiffT.rem’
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
   ;; def=FStar.PtrdiffT.fsti(83,0-85,49); use=FStar.PtrdiffT.fsti(83,0-85,49)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567)
       (HasType @x1 Tm_refine_6ae084591a21f7d4bed34f2acf042fb3)
       (HasType @x2 (FStar.PtrdiffT.t Dummy_value)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fsti(83,8-83,47)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 Prims.int)
          ;; def=FStar.PtrdiffT.fsti(18,21-18,27); use=FStar.PtrdiffT.fsti(83,8-83,47)
          (Valid
           ;; def=FStar.PtrdiffT.fsti(18,21-18,27); use=FStar.PtrdiffT.fsti(83,8-83,47)
           (FStar.PtrdiffT.fits @x3))
          ;; def=FStar.PtrdiffT.fsti(70,13-85,35); use=FStar.PtrdiffT.fsti(83,8-83,47)
          (= (FStar.PtrdiffT.v @x0) @x3))
         ;; def=Prims.fst(427,77-427,89); use=FStar.PtrdiffT.fsti(83,8-83,47)
         (and
          ;; def=FStar.PtrdiffT.fsti(70,20-70,26); use=FStar.PtrdiffT.fsti(85,30-85,35)
          (or
           label_1
           ;; def=FStar.PtrdiffT.fsti(70,20-70,26); use=FStar.PtrdiffT.fsti(83,8-83,47)
           (Valid
            ;; def=FStar.PtrdiffT.fsti(70,20-70,26); use=FStar.PtrdiffT.fsti(83,8-83,47)
            (FStar.PtrdiffT.fits (FStar.PtrdiffT.v @x0))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.PtrdiffT.fsti(83,8-83,47)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Tm_refine_6b07a7df7c7c19089ed2c63d6620b5f0)
              ;; def=Prims.fst(322,26-322,41); use=FStar.PtrdiffT.fsti(83,8-83,47)
              (= @x4 (FStar.PtrdiffT.v @x0))
              ;; def=FStar.PtrdiffT.fsti(70,14-85,35); use=FStar.PtrdiffT.fsti(83,8-83,47)
              (= (FStar.PtrdiffT.v @x0) @x4))
             ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fsti(83,8-83,47)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.int)
                 ;; def=FStar.PtrdiffT.fsti(18,21-18,27); use=FStar.PtrdiffT.fsti(83,8-83,47)
                 (Valid
                  ;; def=FStar.PtrdiffT.fsti(18,21-18,27); use=FStar.PtrdiffT.fsti(83,8-83,47)
                  (FStar.PtrdiffT.fits @x5))
                 ;; def=FStar.PtrdiffT.fsti(70,29-85,41); use=FStar.PtrdiffT.fsti(83,8-83,47)
                 (= (FStar.PtrdiffT.v @x1) @x5))
                ;; def=FStar.PtrdiffT.fsti(70,36-70,52); use=FStar.PtrdiffT.fsti(83,8-83,47)
                (and
                 ;; def=FStar.PtrdiffT.fsti(70,36-70,42); use=FStar.PtrdiffT.fsti(85,36-85,41)
                 (or
                  label_2
                  ;; def=FStar.PtrdiffT.fsti(70,36-70,42); use=FStar.PtrdiffT.fsti(83,8-83,47)
                  (Valid
                   ;; def=FStar.PtrdiffT.fsti(70,36-70,42); use=FStar.PtrdiffT.fsti(83,8-83,47)
                   (FStar.PtrdiffT.fits (FStar.PtrdiffT.v @x1))))
                 ;; def=FStar.PtrdiffT.fsti(70,46-70,52); use=FStar.PtrdiffT.fsti(85,36-85,41)
                 (or
                  label_3
                  ;; def=FStar.PtrdiffT.fsti(70,46-70,52); use=FStar.PtrdiffT.fsti(83,8-83,47)
                  (not (= (FStar.PtrdiffT.v @x1) (BoxInt 0))))))
               :qid @query.3)))
            :qid @query.2))))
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

; QUERY ID: (FStar.PtrdiffT.rem, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Int.mod (Term Term Term) Term)
(declare-fun FStar.Int64.rem (Term Term) Term)
(declare-fun FStar.PtrdiffT.mod_spec (Term Term) Term)
(declare-fun Tm_refine_1d7b4ef1b74a345016b65edcb3a0b11c (Term Term) Term)
(declare-fun Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 (Term) Term)
(declare-fun Tm_refine_ac60b3a483ff3158afbeff9eb077e91b () Term)
; Equation for FStar.Int.mod
;;; Fact-ids: Name FStar.Int.mod; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(147,4-147,7); use=FStar.Int.fsti(147,4-147,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Int.mod @x0 @x1 @x2)
     (Prims.op_Subtraction @x1 (Prims.op_Star (FStar.Int.op_Slash_Subtraction @x1 @x2) @x2)))
    :pattern ((FStar.Int.mod @x0 @x1 @x2))
    :qid equation_FStar.Int.mod))
  :named equation_FStar.Int.mod))
; Equation for FStar.PtrdiffT.mod_spec
;;; Fact-ids: Name FStar.PtrdiffT.mod_spec; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fsti(70,4-70,12); use=FStar.PtrdiffT.fsti(70,4-70,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.PtrdiffT.mod_spec @x0 @x1)
     (Prims.op_Subtraction @x0 (Prims.op_Star (Prims.op_Division @x0 @x1) @x1)))
    :pattern ((FStar.PtrdiffT.mod_spec @x0 @x1))
    :qid equation_FStar.PtrdiffT.mod_spec))
  :named equation_FStar.PtrdiffT.mod_spec))
; haseq for Tm_refine_1d7b4ef1b74a345016b65edcb3a0b11c
;;; Fact-ids: Name FStar.Int64.rem; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(75,37-75,38); use=FStar.Int64.fsti(75,37-75,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1d7b4ef1b74a345016b65edcb3a0b11c @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Int64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1d7b4ef1b74a345016b65edcb3a0b11c @x0 @x1))))
    :qid haseqTm_refine_1d7b4ef1b74a345016b65edcb3a0b11c))
  :named haseqTm_refine_1d7b4ef1b74a345016b65edcb3a0b11c))
; haseq for Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9
;;; Fact-ids: Name FStar.Int.div; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(131,29-131,48); use=FStar.Int.fsti(131,29-131,48)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Int.int_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0))))
    :qid haseqTm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
  :named haseqTm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
; haseq for Tm_refine_ac60b3a483ff3158afbeff9eb077e91b
;;; Fact-ids: Name FStar.PtrdiffT.mod_spec; Namespace FStar.PtrdiffT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_ac60b3a483ff3158afbeff9eb077e91b))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_ac60b3a483ff3158afbeff9eb077e91b))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int64.rem; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(75,37-75,38); use=FStar.Int64.fsti(75,37-75,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1d7b4ef1b74a345016b65edcb3a0b11c @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int64.t Dummy_value))
      ;; def=FStar.Int64.fsti(77,21-77,52); use=FStar.Int64.fsti(77,21-77,52)
      (= (FStar.Int.mod (BoxInt 64) (FStar.Int64.v @x2) (FStar.Int64.v @x3)) (FStar.Int64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1d7b4ef1b74a345016b65edcb3a0b11c @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_1d7b4ef1b74a345016b65edcb3a0b11c))
  :named refinement_interpretation_Tm_refine_1d7b4ef1b74a345016b65edcb3a0b11c))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int.div; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(131,29-131,48); use=FStar.Int.fsti(131,29-131,48)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int.int_t @x2))
      ;; def=FStar.Int.fsti(131,40-131,46); use=FStar.Int.fsti(131,40-131,46)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x2)))
    :qid refinement_interpretation_Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
  :named refinement_interpretation_Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
; refinement_interpretation
;;; Fact-ids: Name FStar.PtrdiffT.mod_spec; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fsti(70,29-70,54); use=FStar.PtrdiffT.fsti(70,29-70,54)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_ac60b3a483ff3158afbeff9eb077e91b)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.PtrdiffT.fsti(70,36-70,42); use=FStar.PtrdiffT.fsti(70,36-70,42)
      (Valid
       ;; def=FStar.PtrdiffT.fsti(70,36-70,42); use=FStar.PtrdiffT.fsti(70,36-70,42)
       (FStar.PtrdiffT.fits @x1))
      ;; def=FStar.PtrdiffT.fsti(70,46-70,52); use=FStar.PtrdiffT.fsti(70,46-70,52)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_ac60b3a483ff3158afbeff9eb077e91b))
    :qid refinement_interpretation_Tm_refine_ac60b3a483ff3158afbeff9eb077e91b))
  :named refinement_interpretation_Tm_refine_ac60b3a483ff3158afbeff9eb077e91b))
; refinement kinding
;;; Fact-ids: Name FStar.Int64.rem; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(75,37-75,38); use=FStar.Int64.fsti(75,37-75,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_1d7b4ef1b74a345016b65edcb3a0b11c @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1d7b4ef1b74a345016b65edcb3a0b11c @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1d7b4ef1b74a345016b65edcb3a0b11c))
  :named refinement_kinding_Tm_refine_1d7b4ef1b74a345016b65edcb3a0b11c))
; refinement kinding
;;; Fact-ids: Name FStar.Int.div; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(131,29-131,48); use=FStar.Int.fsti(131,29-131,48)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
  :named refinement_kinding_Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9))
; refinement kinding
;;; Fact-ids: Name FStar.PtrdiffT.mod_spec; Namespace FStar.PtrdiffT
(assert
 (! (HasType Tm_refine_ac60b3a483ff3158afbeff9eb077e91b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_ac60b3a483ff3158afbeff9eb077e91b))
; free var typing
;;; Fact-ids: Name FStar.Int.mod; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(147,4-147,7); use=FStar.Int.fsti(147,4-147,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.Int.int_t @x0))
      (HasType @x2 (Tm_refine_83ac8ca0eae25a164d9f9c0d728fbff9 @x0)))
     (HasType (FStar.Int.mod @x0 @x1 @x2) (FStar.Int.int_t @x0)))
    :pattern ((FStar.Int.mod @x0 @x1 @x2))
    :qid typing_FStar.Int.mod))
  :named typing_FStar.Int.mod))
; free var typing
;;; Fact-ids: Name FStar.Int64.rem; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(75,4-75,7); use=FStar.Int64.fsti(75,4-75,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.Int64.fsti(76,12-76,33); use=FStar.Int64.fsti(76,12-76,33)
      (Valid
       ;; def=FStar.Int64.fsti(76,12-76,33); use=FStar.Int64.fsti(76,12-76,33)
       (FStar.Int.size
        (FStar.Int.op_Slash_Subtraction (FStar.Int64.v @x0) (FStar.Int64.v @x1))
        (BoxInt 64)))
      (HasType @x0 (FStar.Int64.t Dummy_value))
      (HasType @x1 Tm_refine_628f456abb4ff7ec3d24a18ea94ac133))
     (HasType (FStar.Int64.rem @x0 @x1) (Tm_refine_1d7b4ef1b74a345016b65edcb3a0b11c @x0 @x1)))
    :pattern ((FStar.Int64.rem @x0 @x1))
    :qid typing_FStar.Int64.rem))
  :named typing_FStar.Int64.rem))
; free var typing
;;; Fact-ids: Name FStar.PtrdiffT.mod_spec; Namespace FStar.PtrdiffT
(assert
 (! ;; def=FStar.PtrdiffT.fsti(70,4-70,12); use=FStar.PtrdiffT.fsti(70,4-70,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Tm_refine_6b07a7df7c7c19089ed2c63d6620b5f0)
      (HasType @x1 Tm_refine_ac60b3a483ff3158afbeff9eb077e91b))
     (HasType (FStar.PtrdiffT.mod_spec @x0 @x1) Tm_refine_6b07a7df7c7c19089ed2c63d6620b5f0))
    :pattern ((FStar.PtrdiffT.mod_spec @x0 @x1))
    :qid typing_FStar.PtrdiffT.mod_spec))
  :named typing_FStar.PtrdiffT.mod_spec))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (x: a: FStar.PtrdiffT.t{FStar.PtrdiffT.v a >= 0})
;   (y: b: FStar.PtrdiffT.t{FStar.PtrdiffT.v b > 0}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.PtrdiffT.t).
;     (forall (pure_result: FStar.PtrdiffT.t).
;         FStar.PtrdiffT.mod_spec (FStar.PtrdiffT.v x) (FStar.PtrdiffT.v y) =
;         FStar.PtrdiffT.v pure_result ==>
;         p pure_result) ==>
;     (FStar.Int64.v y >= FStar.PtrdiffT.min_bound /\ FStar.Int64.v y <= FStar.PtrdiffT.max_bound /\
;       FStar.PtrdiffT.v y > 0 ==>
;       FStar.Int64.v y <> 0) /\
;     (forall (any_result: b: FStar.PtrdiffT.t{FStar.PtrdiffT.v b > 0}).
;         y == any_result ==>
;         FStar.Int.size (FStar.Int64.v x /- FStar.Int64.v y) 64 /\
;         (forall (pure_result: FStar.Int64.t).
;             FStar.Int.mod (FStar.Int64.v x) (FStar.Int64.v y) = FStar.Int64.v pure_result ==>
;             FStar.Int64.rem x y == pure_result ==>
;             FStar.Int64.v (FStar.Int64.rem x y) >= FStar.PtrdiffT.min_bound /\
;             FStar.Int64.v (FStar.Int64.rem x y) <= FStar.PtrdiffT.max_bound /\
;             (forall (return_val: FStar.PtrdiffT.t).
;                 return_val == FStar.Int64.rem x y ==>
;                 return_val == FStar.Int64.rem x y ==>
;                 (forall (return_val: FStar.PtrdiffT.t). return_val == return_val ==> p return_val)))
;     )
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rem’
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
       (HasType @x0 Tm_refine_b2ca36b5b680a6837d66d3c40a2bd567)
       (HasType @x1 Tm_refine_6ae084591a21f7d4bed34f2acf042fb3))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero (FStar.PtrdiffT.t Dummy_value)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(51,14-51,25)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 (FStar.PtrdiffT.t Dummy_value)))
              ;; def=FStar.PtrdiffT.fsti(85,21-85,47); use=FStar.PtrdiffT.fst(51,14-51,25)
              (or
               label_2
               ;; def=FStar.PtrdiffT.fsti(85,21-85,47); use=FStar.PtrdiffT.fst(51,14-51,25)
               (=
                (FStar.PtrdiffT.mod_spec (FStar.PtrdiffT.v @x0) (FStar.PtrdiffT.v @x1))
                (FStar.PtrdiffT.v @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(51,14-51,25)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(51,14-51,25)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(51,14-51,25)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(51,14-51,25)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.PtrdiffT.fst(51,14-51,25)
         (and
          (implies
           ;; def=FStar.PtrdiffT.fsti(83,29-83,36); use=FStar.PtrdiffT.fst(51,24-51,25)
           (and
            ;; def=FStar.PtrdiffT.fst(20,16-20,36); use=FStar.PtrdiffT.fst(51,24-51,25)
            (>=
             (BoxInt_proj_0 (FStar.Int64.v @x1))
             (BoxInt_proj_0
              (FStar.Ghost.reveal U_zero Prims.int (FStar.PtrdiffT.min_bound Dummy_value))))
            ;; def=FStar.PtrdiffT.fst(20,40-20,60); use=FStar.PtrdiffT.fst(51,24-51,25)
            (<=
             (BoxInt_proj_0 (FStar.Int64.v @x1))
             (BoxInt_proj_0
              (FStar.Ghost.reveal U_zero Prims.int (FStar.PtrdiffT.max_bound Dummy_value))))
            ;; def=FStar.PtrdiffT.fsti(83,29-83,36); use=FStar.PtrdiffT.fst(51,24-51,25)
            (> (BoxInt_proj_0 (FStar.PtrdiffT.v @x1)) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=FStar.Int64.fsti(75,19-75,27); use=FStar.PtrdiffT.fst(51,24-51,25)
           (or
            label_3
            ;; def=FStar.Int64.fsti(75,19-75,27); use=FStar.PtrdiffT.fst(51,24-51,25)
            (not (= (FStar.Int64.v @x1) (BoxInt 0)))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.PtrdiffT.fst(51,14-51,25)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Tm_refine_6ae084591a21f7d4bed34f2acf042fb3)
              ;; def=FStar.Int64.fsti(75,15-75,16); use=FStar.PtrdiffT.fst(51,14-51,25)
              (= @x1 @x3))
             ;; def=Prims.fst(409,29-409,97); use=FStar.PtrdiffT.fst(51,18-51,21)
             (and
              ;; def=FStar.Int64.fsti(76,12-76,33); use=FStar.PtrdiffT.fst(51,18-51,21)
              (or
               label_4
               ;; def=FStar.Int64.fsti(76,12-76,33); use=FStar.PtrdiffT.fst(51,18-51,21)
               (Valid
                ;; def=FStar.Int64.fsti(76,12-76,33); use=FStar.PtrdiffT.fst(51,18-51,21)
                (FStar.Int.size
                 (FStar.Int.op_Slash_Subtraction (FStar.Int64.v @x0) (FStar.Int64.v @x1))
                 (BoxInt 64))))
              ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(51,18-51,21)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 (FStar.Int64.t Dummy_value))
                  ;; def=FStar.Int64.fsti(77,21-77,52); use=FStar.PtrdiffT.fst(51,18-51,21)
                  (=
                   (FStar.Int.mod (BoxInt 64) (FStar.Int64.v @x0) (FStar.Int64.v @x1))
                   (FStar.Int64.v @x4))
                  ;; def=FStar.PtrdiffT.fsti(83,46-83,47); use=FStar.PtrdiffT.fst(51,14-51,25)
                  (= (FStar.Int64.rem @x0 @x1) @x4))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.PtrdiffT.fst(51,14-51,25)
                 (and
                  ;; def=FStar.PtrdiffT.fst(20,16-20,36); use=FStar.PtrdiffT.fst(51,14-51,25)
                  (or
                   label_5
                   ;; def=FStar.PtrdiffT.fst(20,16-20,36); use=FStar.PtrdiffT.fst(51,14-51,25)
                   (>=
                    (BoxInt_proj_0 (FStar.Int64.v (FStar.Int64.rem @x0 @x1)))
                    (BoxInt_proj_0
                     (FStar.Ghost.reveal U_zero Prims.int (FStar.PtrdiffT.min_bound Dummy_value)))))
                  ;; def=FStar.PtrdiffT.fst(20,40-20,60); use=FStar.PtrdiffT.fst(51,14-51,25)
                  (or
                   label_6
                   ;; def=FStar.PtrdiffT.fst(20,40-20,60); use=FStar.PtrdiffT.fst(51,14-51,25)
                   (<=
                    (BoxInt_proj_0 (FStar.Int64.v (FStar.Int64.rem @x0 @x1)))
                    (BoxInt_proj_0
                     (FStar.Ghost.reveal U_zero Prims.int (FStar.PtrdiffT.max_bound Dummy_value)))))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.PtrdiffT.fst(51,14-51,25)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (HasType @x5 (FStar.PtrdiffT.t Dummy_value))
                      ;; def=Prims.fst(322,26-322,41); use=FStar.PtrdiffT.fst(51,14-51,25)
                      (= @x5 (FStar.Int64.rem @x0 @x1))
                      ;; def=FStar.PtrdiffT.fst(51,14-51,25); use=FStar.PtrdiffT.fst(51,14-51,25)
                      (= @x5 (FStar.Int64.rem @x0 @x1)))
                     ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 (FStar.PtrdiffT.t Dummy_value))
                         ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                         (= @x6 @x5))
                        ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                        (Valid
                         ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                         (ApplyTT @x2 @x6)))
                       :qid @query.6)))
                    :qid @query.5))))
                :qid @query.4))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.PtrdiffT.rem, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Int.gt (Term Term Term) Term)
(declare-fun FStar.Int64.gt (Term Term) Term)
(declare-fun Prims.op_GreaterThan (Term Term) Term)
; Equation for FStar.Int.gt
;;; Fact-ids: Name FStar.Int.gt; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(153,4-153,6); use=FStar.Int.fsti(153,4-153,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.Int.gt @x0 @x1 @x2) (Prims.op_GreaterThan @x1 @x2))
    :pattern ((FStar.Int.gt @x0 @x1 @x2))
    :qid equation_FStar.Int.gt))
  :named equation_FStar.Int.gt))
; Equation for FStar.Int64.gt
;;; Fact-ids: Name FStar.Int64.gt; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(131,4-131,6); use=FStar.Int64.fsti(131,4-131,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Int64.gt @x0 @x1) (FStar.Int.gt (BoxInt 64) (FStar.Int64.v @x0) (FStar.Int64.v @x1)))
    :pattern ((FStar.Int64.gt @x0 @x1))
    :qid equation_FStar.Int64.gt))
  :named equation_FStar.Int64.gt))
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_GreaterThan @x0 @x1) (BoxBool (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid primitive_Prims.op_GreaterThan))
  :named primitive_Prims.op_GreaterThan))
; free var typing
;;; Fact-ids: Name FStar.Int.gt; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(153,4-153,6); use=FStar.Int.fsti(153,4-153,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.Int.int_t @x0))
      (HasType @x2 (FStar.Int.int_t @x0)))
     (HasType (FStar.Int.gt @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Int.gt @x0 @x1 @x2))
    :qid typing_FStar.Int.gt))
  :named typing_FStar.Int.gt))
; free var typing
;;; Fact-ids: Name FStar.Int64.gt; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(131,4-131,6); use=FStar.Int64.fsti(131,4-131,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.Int64.t Dummy_value)) (HasType @x1 (FStar.Int64.t Dummy_value)))
     (HasType (FStar.Int64.gt @x0 @x1) Prims.bool))
    :pattern ((FStar.Int64.gt @x0 @x1))
    :qid typing_FStar.Int64.gt))
  :named typing_FStar.Int64.gt))
; free var typing
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_GreaterThan @x0 @x1) Prims.bool))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid typing_Prims.op_GreaterThan))
  :named typing_Prims.op_GreaterThan))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.PtrdiffT.t) (y: FStar.PtrdiffT.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.bool).
;     (forall (pure_result: Prims.bool).
;         pure_result == (FStar.PtrdiffT.v x > FStar.PtrdiffT.v y) ==> p pure_result) ==>
;     (forall (return_val: Prims.bool). return_val == FStar.Int64.gt x y ==> p return_val)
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
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (FStar.PtrdiffT.t Dummy_value)) (HasType @x1 (FStar.PtrdiffT.t Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.bool))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(52,13-52,23)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.bool))
              ;; def=FStar.PtrdiffT.fsti(90,21-90,37); use=FStar.PtrdiffT.fst(52,13-52,23)
              (or
               label_2
               ;; def=FStar.PtrdiffT.fsti(90,21-90,37); use=FStar.PtrdiffT.fst(52,13-52,23)
               (= @x3 (Prims.op_GreaterThan (FStar.PtrdiffT.v @x0) (FStar.PtrdiffT.v @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(52,13-52,23)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(52,13-52,23)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(52,13-52,23)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(52,13-52,23)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.bool)
             ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
             (= @x3 (FStar.Int64.gt @x0 @x1)))
            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
            (Valid
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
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

; QUERY ID: (FStar.PtrdiffT.gt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Int.gte (Term Term Term) Term)
(declare-fun FStar.Int64.gte (Term Term) Term)
; Equation for FStar.Int.gte
;;; Fact-ids: Name FStar.Int.gte; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(154,4-154,7); use=FStar.Int.fsti(154,4-154,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.Int.gte @x0 @x1 @x2) (Prims.op_GreaterThanOrEqual @x1 @x2))
    :pattern ((FStar.Int.gte @x0 @x1 @x2))
    :qid equation_FStar.Int.gte))
  :named equation_FStar.Int.gte))
; Equation for FStar.Int64.gte
;;; Fact-ids: Name FStar.Int64.gte; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(132,4-132,7); use=FStar.Int64.fsti(132,4-132,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Int64.gte @x0 @x1)
     (FStar.Int.gte (BoxInt 64) (FStar.Int64.v @x0) (FStar.Int64.v @x1)))
    :pattern ((FStar.Int64.gte @x0 @x1))
    :qid equation_FStar.Int64.gte))
  :named equation_FStar.Int64.gte))
; free var typing
;;; Fact-ids: Name FStar.Int.gte; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(154,4-154,7); use=FStar.Int.fsti(154,4-154,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.Int.int_t @x0))
      (HasType @x2 (FStar.Int.int_t @x0)))
     (HasType (FStar.Int.gte @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Int.gte @x0 @x1 @x2))
    :qid typing_FStar.Int.gte))
  :named typing_FStar.Int.gte))
; free var typing
;;; Fact-ids: Name FStar.Int64.gte; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(132,4-132,7); use=FStar.Int64.fsti(132,4-132,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.Int64.t Dummy_value)) (HasType @x1 (FStar.Int64.t Dummy_value)))
     (HasType (FStar.Int64.gte @x0 @x1) Prims.bool))
    :pattern ((FStar.Int64.gte @x0 @x1))
    :qid typing_FStar.Int64.gte))
  :named typing_FStar.Int64.gte))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.PtrdiffT.t) (y: FStar.PtrdiffT.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.bool).
;     (forall (pure_result: Prims.bool).
;         pure_result == (FStar.PtrdiffT.v x >= FStar.PtrdiffT.v y) ==> p pure_result) ==>
;     (forall (return_val: Prims.bool). return_val == FStar.Int64.gte x y ==> p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let gte’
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
      (and (HasType @x0 (FStar.PtrdiffT.t Dummy_value)) (HasType @x1 (FStar.PtrdiffT.t Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.bool))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(53,14-53,25)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.bool))
              ;; def=FStar.PtrdiffT.fsti(95,21-95,38); use=FStar.PtrdiffT.fst(53,14-53,25)
              (or
               label_2
               ;; def=FStar.PtrdiffT.fsti(95,21-95,38); use=FStar.PtrdiffT.fst(53,14-53,25)
               (= @x3 (Prims.op_GreaterThanOrEqual (FStar.PtrdiffT.v @x0) (FStar.PtrdiffT.v @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(53,14-53,25)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(53,14-53,25)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(53,14-53,25)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(53,14-53,25)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.bool)
             ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
             (= @x3 (FStar.Int64.gte @x0 @x1)))
            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
            (Valid
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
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

; QUERY ID: (FStar.PtrdiffT.gte, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Int.lt (Term Term Term) Term)
(declare-fun FStar.Int64.lt (Term Term) Term)
; Equation for FStar.Int.lt
;;; Fact-ids: Name FStar.Int.lt; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(155,4-155,6); use=FStar.Int.fsti(155,4-155,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.Int.lt @x0 @x1 @x2) (Prims.op_LessThan @x1 @x2))
    :pattern ((FStar.Int.lt @x0 @x1 @x2))
    :qid equation_FStar.Int.lt))
  :named equation_FStar.Int.lt))
; Equation for FStar.Int64.lt
;;; Fact-ids: Name FStar.Int64.lt; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(133,4-133,6); use=FStar.Int64.fsti(133,4-133,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Int64.lt @x0 @x1) (FStar.Int.lt (BoxInt 64) (FStar.Int64.v @x0) (FStar.Int64.v @x1)))
    :pattern ((FStar.Int64.lt @x0 @x1))
    :qid equation_FStar.Int64.lt))
  :named equation_FStar.Int64.lt))
; free var typing
;;; Fact-ids: Name FStar.Int.lt; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(155,4-155,6); use=FStar.Int.fsti(155,4-155,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.Int.int_t @x0))
      (HasType @x2 (FStar.Int.int_t @x0)))
     (HasType (FStar.Int.lt @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Int.lt @x0 @x1 @x2))
    :qid typing_FStar.Int.lt))
  :named typing_FStar.Int.lt))
; free var typing
;;; Fact-ids: Name FStar.Int64.lt; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(133,4-133,6); use=FStar.Int64.fsti(133,4-133,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.Int64.t Dummy_value)) (HasType @x1 (FStar.Int64.t Dummy_value)))
     (HasType (FStar.Int64.lt @x0 @x1) Prims.bool))
    :pattern ((FStar.Int64.lt @x0 @x1))
    :qid typing_FStar.Int64.lt))
  :named typing_FStar.Int64.lt))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.PtrdiffT.t) (y: FStar.PtrdiffT.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.bool).
;     (forall (pure_result: Prims.bool).
;         pure_result == (FStar.PtrdiffT.v x < FStar.PtrdiffT.v y) ==> p pure_result) ==>
;     (forall (return_val: Prims.bool). return_val == FStar.Int64.lt x y ==> p return_val)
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
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (FStar.PtrdiffT.t Dummy_value)) (HasType @x1 (FStar.PtrdiffT.t Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.bool))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(54,13-54,23)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.bool))
              ;; def=FStar.PtrdiffT.fsti(100,21-100,37); use=FStar.PtrdiffT.fst(54,13-54,23)
              (or
               label_2
               ;; def=FStar.PtrdiffT.fsti(100,21-100,37); use=FStar.PtrdiffT.fst(54,13-54,23)
               (= @x3 (Prims.op_LessThan (FStar.PtrdiffT.v @x0) (FStar.PtrdiffT.v @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(54,13-54,23)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(54,13-54,23)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(54,13-54,23)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(54,13-54,23)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.bool)
             ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
             (= @x3 (FStar.Int64.lt @x0 @x1)))
            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
            (Valid
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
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

; QUERY ID: (FStar.PtrdiffT.lt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Int.lte (Term Term Term) Term)
(declare-fun FStar.Int64.lte (Term Term) Term)
; Equation for FStar.Int.lte
;;; Fact-ids: Name FStar.Int.lte; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(156,4-156,7); use=FStar.Int.fsti(156,4-156,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.Int.lte @x0 @x1 @x2) (Prims.op_LessThanOrEqual @x1 @x2))
    :pattern ((FStar.Int.lte @x0 @x1 @x2))
    :qid equation_FStar.Int.lte))
  :named equation_FStar.Int.lte))
; Equation for FStar.Int64.lte
;;; Fact-ids: Name FStar.Int64.lte; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(134,4-134,7); use=FStar.Int64.fsti(134,4-134,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Int64.lte @x0 @x1)
     (FStar.Int.lte (BoxInt 64) (FStar.Int64.v @x0) (FStar.Int64.v @x1)))
    :pattern ((FStar.Int64.lte @x0 @x1))
    :qid equation_FStar.Int64.lte))
  :named equation_FStar.Int64.lte))
; free var typing
;;; Fact-ids: Name FStar.Int.lte; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(156,4-156,7); use=FStar.Int.fsti(156,4-156,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.Int.int_t @x0))
      (HasType @x2 (FStar.Int.int_t @x0)))
     (HasType (FStar.Int.lte @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Int.lte @x0 @x1 @x2))
    :qid typing_FStar.Int.lte))
  :named typing_FStar.Int.lte))
; free var typing
;;; Fact-ids: Name FStar.Int64.lte; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(134,4-134,7); use=FStar.Int64.fsti(134,4-134,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.Int64.t Dummy_value)) (HasType @x1 (FStar.Int64.t Dummy_value)))
     (HasType (FStar.Int64.lte @x0 @x1) Prims.bool))
    :pattern ((FStar.Int64.lte @x0 @x1))
    :qid typing_FStar.Int64.lte))
  :named typing_FStar.Int64.lte))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.PtrdiffT.t) (y: FStar.PtrdiffT.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.bool).
;     (forall (pure_result: Prims.bool).
;         pure_result == (FStar.PtrdiffT.v x <= FStar.PtrdiffT.v y) ==> p pure_result) ==>
;     (forall (return_val: Prims.bool). return_val == FStar.Int64.lte x y ==> p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lte’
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
      (and (HasType @x0 (FStar.PtrdiffT.t Dummy_value)) (HasType @x1 (FStar.PtrdiffT.t Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.bool))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PtrdiffT.fst(55,14-55,25)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.bool))
              ;; def=FStar.PtrdiffT.fsti(105,21-105,38); use=FStar.PtrdiffT.fst(55,14-55,25)
              (or
               label_2
               ;; def=FStar.PtrdiffT.fsti(105,21-105,38); use=FStar.PtrdiffT.fst(55,14-55,25)
               (= @x3 (Prims.op_LessThanOrEqual (FStar.PtrdiffT.v @x0) (FStar.PtrdiffT.v @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(55,14-55,25)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(55,14-55,25)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(55,14-55,25)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.PtrdiffT.fst(55,14-55,25)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.bool)
             ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
             (= @x3 (FStar.Int64.lte @x0 @x1)))
            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
            (Valid
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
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

; QUERY ID: (FStar.PtrdiffT.lte, 1)
; STATUS: unsat
