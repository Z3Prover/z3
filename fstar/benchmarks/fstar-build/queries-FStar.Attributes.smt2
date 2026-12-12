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
(declare-fun FStar.Attributes.CAbstractStruct () Term)
; data constructor proxy: FStar.Attributes.CAbstractStruct
(declare-fun FStar.Attributes.CAbstractStruct@tok () Term)
; Constructor
(declare-fun FStar.Attributes.CCConv (Term) Term)
; Projector
(declare-fun FStar.Attributes.CCConv_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Attributes.CConst (Term) Term)
; Projector
(declare-fun FStar.Attributes.CConst_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Attributes.CEpilogue (Term) Term)
; Projector
(declare-fun FStar.Attributes.CEpilogue_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Attributes.CIfDef () Term)
; data constructor proxy: FStar.Attributes.CIfDef
(declare-fun FStar.Attributes.CIfDef@tok () Term)
; Constructor
(declare-fun FStar.Attributes.CInline () Term)
; data constructor proxy: FStar.Attributes.CInline
(declare-fun FStar.Attributes.CInline@tok () Term)
; Constructor
(declare-fun FStar.Attributes.CMacro () Term)
; data constructor proxy: FStar.Attributes.CMacro
(declare-fun FStar.Attributes.CMacro@tok () Term)
; Constructor
(declare-fun FStar.Attributes.CNoInline () Term)
; data constructor proxy: FStar.Attributes.CNoInline
(declare-fun FStar.Attributes.CNoInline@tok () Term)
; Constructor
(declare-fun FStar.Attributes.CPrologue (Term) Term)
; Projector
(declare-fun FStar.Attributes.CPrologue_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Attributes.Comment (Term) Term)
; Projector
(declare-fun FStar.Attributes.Comment_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Attributes.Gc () Term)
; data constructor proxy: FStar.Attributes.Gc
(declare-fun FStar.Attributes.Gc@tok () Term)
; Constructor
(declare-fun FStar.Attributes.PpxDerivingShow () Term)
; data constructor proxy: FStar.Attributes.PpxDerivingShow
(declare-fun FStar.Attributes.PpxDerivingShow@tok () Term)
; Constructor
(declare-fun FStar.Attributes.PpxDerivingShowConstant (Term) Term)
; Projector
(declare-fun FStar.Attributes.PpxDerivingShowConstant_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Attributes.PpxDerivingYoJson () Term)
; data constructor proxy: FStar.Attributes.PpxDerivingYoJson
(declare-fun FStar.Attributes.PpxDerivingYoJson@tok () Term)
; Constructor
(declare-fun FStar.Attributes.Substitute () Term)
; data constructor proxy: FStar.Attributes.Substitute
(declare-fun FStar.Attributes.Substitute@tok () Term)
; Constructor
(declare-fun FStar.Attributes.__internal_ocaml_attributes () Term)
(declare-fun FStar.Attributes.uu___is_PpxDerivingShowConstant (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.string () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_bc20f546043cbc577e051a381f558945 () Term)
; Discriminator definition
(define-fun is-FStar.Attributes.CAbstractStruct ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 256) (= __@x0 FStar.Attributes.CAbstractStruct)))
; Discriminator definition
(define-fun is-FStar.Attributes.CCConv ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 251)
  (= __@x0 (FStar.Attributes.CCConv (FStar.Attributes.CCConv_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Attributes.CConst ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 246)
  (= __@x0 (FStar.Attributes.CConst (FStar.Attributes.CConst_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Attributes.CEpilogue ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 241)
  (= __@x0 (FStar.Attributes.CEpilogue (FStar.Attributes.CEpilogue_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Attributes.CIfDef ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 258) (= __@x0 FStar.Attributes.CIfDef)))
; Discriminator definition
(define-fun is-FStar.Attributes.CInline ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 225) (= __@x0 FStar.Attributes.CInline)))
; Discriminator definition
(define-fun is-FStar.Attributes.CMacro ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 260) (= __@x0 FStar.Attributes.CMacro)))
; Discriminator definition
(define-fun is-FStar.Attributes.CNoInline ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 262) (= __@x0 FStar.Attributes.CNoInline)))
; Discriminator definition
(define-fun is-FStar.Attributes.CPrologue ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 236)
  (= __@x0 (FStar.Attributes.CPrologue (FStar.Attributes.CPrologue_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Attributes.Comment ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 231)
  (= __@x0 (FStar.Attributes.Comment (FStar.Attributes.Comment_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Attributes.Gc ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 229) (= __@x0 FStar.Attributes.Gc)))
; Discriminator definition
(define-fun is-FStar.Attributes.PpxDerivingShow ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 216) (= __@x0 FStar.Attributes.PpxDerivingShow)))
; Discriminator definition
(define-fun is-FStar.Attributes.PpxDerivingShowConstant ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 218)
  (=
   __@x0
   (FStar.Attributes.PpxDerivingShowConstant (FStar.Attributes.PpxDerivingShowConstant_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Attributes.PpxDerivingYoJson ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 223) (= __@x0 FStar.Attributes.PpxDerivingYoJson)))
; Discriminator definition
(define-fun is-FStar.Attributes.Substitute ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 227) (= __@x0 FStar.Attributes.Substitute)))
; Assumption: FStar.Attributes.__internal_ocaml_attributes__uu___haseq
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes__uu___haseq; Namespace FStar.Attributes
(assert
 (! (Valid (Prims.hasEq U_zero FStar.Attributes.__internal_ocaml_attributes))
  :named assumption_FStar.Attributes.__internal_ocaml_attributes__uu___haseq))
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
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (= 256 (Term_constr_id FStar.Attributes.CAbstractStruct))
  :named constructor_distinct_FStar.Attributes.CAbstractStruct))
; Constructor distinct
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(60,4-60,10); use=FStar.Attributes.fsti(60,4-60,10)
  (forall ((@x0 Term))
   (! (= 251 (Term_constr_id (FStar.Attributes.CCConv @x0)))
    :pattern ((FStar.Attributes.CCConv @x0))
    :qid constructor_distinct_FStar.Attributes.CCConv))
  :named constructor_distinct_FStar.Attributes.CCConv))
; Constructor distinct
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(54,4-54,10); use=FStar.Attributes.fsti(54,4-54,10)
  (forall ((@x0 Term))
   (! (= 246 (Term_constr_id (FStar.Attributes.CConst @x0)))
    :pattern ((FStar.Attributes.CConst @x0))
    :qid constructor_distinct_FStar.Attributes.CConst))
  :named constructor_distinct_FStar.Attributes.CConst))
; Constructor distinct
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(53,4-53,13); use=FStar.Attributes.fsti(53,4-53,13)
  (forall ((@x0 Term))
   (! (= 241 (Term_constr_id (FStar.Attributes.CEpilogue @x0)))
    :pattern ((FStar.Attributes.CEpilogue @x0))
    :qid constructor_distinct_FStar.Attributes.CEpilogue))
  :named constructor_distinct_FStar.Attributes.CEpilogue))
; Constructor distinct
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (= 258 (Term_constr_id FStar.Attributes.CIfDef))
  :named constructor_distinct_FStar.Attributes.CIfDef))
; Constructor distinct
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (= 225 (Term_constr_id FStar.Attributes.CInline))
  :named constructor_distinct_FStar.Attributes.CInline))
; Constructor distinct
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (= 260 (Term_constr_id FStar.Attributes.CMacro))
  :named constructor_distinct_FStar.Attributes.CMacro))
; Constructor distinct
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (= 262 (Term_constr_id FStar.Attributes.CNoInline))
  :named constructor_distinct_FStar.Attributes.CNoInline))
; Constructor distinct
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(50,4-50,13); use=FStar.Attributes.fsti(50,4-50,13)
  (forall ((@x0 Term))
   (! (= 236 (Term_constr_id (FStar.Attributes.CPrologue @x0)))
    :pattern ((FStar.Attributes.CPrologue @x0))
    :qid constructor_distinct_FStar.Attributes.CPrologue))
  :named constructor_distinct_FStar.Attributes.CPrologue))
; Constructor distinct
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(47,4-47,11); use=FStar.Attributes.fsti(47,4-47,11)
  (forall ((@x0 Term))
   (! (= 231 (Term_constr_id (FStar.Attributes.Comment @x0)))
    :pattern ((FStar.Attributes.Comment @x0))
    :qid constructor_distinct_FStar.Attributes.Comment))
  :named constructor_distinct_FStar.Attributes.Comment))
; Constructor distinct
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (= 229 (Term_constr_id FStar.Attributes.Gc)) :named constructor_distinct_FStar.Attributes.Gc))
; Constructor distinct
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (= 216 (Term_constr_id FStar.Attributes.PpxDerivingShow))
  :named constructor_distinct_FStar.Attributes.PpxDerivingShow))
; Constructor distinct
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(33,4-33,27); use=FStar.Attributes.fsti(33,4-33,27)
  (forall ((@x0 Term))
   (! (= 218 (Term_constr_id (FStar.Attributes.PpxDerivingShowConstant @x0)))
    :pattern ((FStar.Attributes.PpxDerivingShowConstant @x0))
    :qid constructor_distinct_FStar.Attributes.PpxDerivingShowConstant))
  :named constructor_distinct_FStar.Attributes.PpxDerivingShowConstant))
; Constructor distinct
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (= 223 (Term_constr_id FStar.Attributes.PpxDerivingYoJson))
  :named constructor_distinct_FStar.Attributes.PpxDerivingYoJson))
; Constructor distinct
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (= 227 (Term_constr_id FStar.Attributes.Substitute))
  :named constructor_distinct_FStar.Attributes.Substitute))
; Constructor distinct
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (= 210 (Term_constr_id FStar.Attributes.__internal_ocaml_attributes))
  :named constructor_distinct_FStar.Attributes.__internal_ocaml_attributes))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (= 203 (Term_constr_id Prims.string)) :named constructor_distinct_Prims.string))
; data constructor typing elim
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(60,4-60,10); use=FStar.Attributes.fsti(60,4-60,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Attributes.CCConv @x1)
      FStar.Attributes.__internal_ocaml_attributes)
     (HasTypeFuel @u0 @x1 Prims.string))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Attributes.CCConv @x1)
       FStar.Attributes.__internal_ocaml_attributes))
    :qid data_elim_FStar.Attributes.CCConv))
  :named data_elim_FStar.Attributes.CCConv))
; data constructor typing elim
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(54,4-54,10); use=FStar.Attributes.fsti(54,4-54,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Attributes.CConst @x1)
      FStar.Attributes.__internal_ocaml_attributes)
     (HasTypeFuel @u0 @x1 Prims.string))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Attributes.CConst @x1)
       FStar.Attributes.__internal_ocaml_attributes))
    :qid data_elim_FStar.Attributes.CConst))
  :named data_elim_FStar.Attributes.CConst))
; data constructor typing elim
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(53,4-53,13); use=FStar.Attributes.fsti(53,4-53,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Attributes.CEpilogue @x1)
      FStar.Attributes.__internal_ocaml_attributes)
     (HasTypeFuel @u0 @x1 Prims.string))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Attributes.CEpilogue @x1)
       FStar.Attributes.__internal_ocaml_attributes))
    :qid data_elim_FStar.Attributes.CEpilogue))
  :named data_elim_FStar.Attributes.CEpilogue))
; data constructor typing elim
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(50,4-50,13); use=FStar.Attributes.fsti(50,4-50,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Attributes.CPrologue @x1)
      FStar.Attributes.__internal_ocaml_attributes)
     (HasTypeFuel @u0 @x1 Prims.string))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Attributes.CPrologue @x1)
       FStar.Attributes.__internal_ocaml_attributes))
    :qid data_elim_FStar.Attributes.CPrologue))
  :named data_elim_FStar.Attributes.CPrologue))
; data constructor typing elim
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(47,4-47,11); use=FStar.Attributes.fsti(47,4-47,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Attributes.Comment @x1)
      FStar.Attributes.__internal_ocaml_attributes)
     (HasTypeFuel @u0 @x1 Prims.string))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Attributes.Comment @x1)
       FStar.Attributes.__internal_ocaml_attributes))
    :qid data_elim_FStar.Attributes.Comment))
  :named data_elim_FStar.Attributes.Comment))
; data constructor typing elim
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(33,4-33,27); use=FStar.Attributes.fsti(33,4-33,27)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Attributes.PpxDerivingShowConstant @x1)
      FStar.Attributes.__internal_ocaml_attributes)
     (HasTypeFuel @u0 @x1 Prims.string))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Attributes.PpxDerivingShowConstant @x1)
       FStar.Attributes.__internal_ocaml_attributes))
    :qid data_elim_FStar.Attributes.PpxDerivingShowConstant))
  :named data_elim_FStar.Attributes.PpxDerivingShowConstant))
; data constructor typing intro
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(61,4-61,19); use=FStar.Attributes.fsti(61,4-61,19)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Attributes.CAbstractStruct FStar.Attributes.__internal_ocaml_attributes)
    :pattern
     ((HasTypeFuel @u0 FStar.Attributes.CAbstractStruct FStar.Attributes.__internal_ocaml_attributes))
    :qid data_typing_intro_FStar.Attributes.CAbstractStruct@tok))
  :named data_typing_intro_FStar.Attributes.CAbstractStruct@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(60,4-60,10); use=FStar.Attributes.fsti(60,4-60,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Prims.string)
     (HasTypeFuel @u0 (FStar.Attributes.CCConv @x1) FStar.Attributes.__internal_ocaml_attributes))
    :pattern
     ((HasTypeFuel @u0 (FStar.Attributes.CCConv @x1) FStar.Attributes.__internal_ocaml_attributes))
    :qid data_typing_intro_FStar.Attributes.CCConv@tok))
  :named data_typing_intro_FStar.Attributes.CCConv@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(54,4-54,10); use=FStar.Attributes.fsti(54,4-54,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Prims.string)
     (HasTypeFuel @u0 (FStar.Attributes.CConst @x1) FStar.Attributes.__internal_ocaml_attributes))
    :pattern
     ((HasTypeFuel @u0 (FStar.Attributes.CConst @x1) FStar.Attributes.__internal_ocaml_attributes))
    :qid data_typing_intro_FStar.Attributes.CConst@tok))
  :named data_typing_intro_FStar.Attributes.CConst@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(53,4-53,13); use=FStar.Attributes.fsti(53,4-53,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Prims.string)
     (HasTypeFuel @u0 (FStar.Attributes.CEpilogue @x1) FStar.Attributes.__internal_ocaml_attributes))
    :pattern
     ((HasTypeFuel @u0 (FStar.Attributes.CEpilogue @x1) FStar.Attributes.__internal_ocaml_attributes))
    :qid data_typing_intro_FStar.Attributes.CEpilogue@tok))
  :named data_typing_intro_FStar.Attributes.CEpilogue@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(66,4-66,10); use=FStar.Attributes.fsti(66,4-66,10)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Attributes.CIfDef FStar.Attributes.__internal_ocaml_attributes)
    :pattern
     ((HasTypeFuel @u0 FStar.Attributes.CIfDef FStar.Attributes.__internal_ocaml_attributes))
    :qid data_typing_intro_FStar.Attributes.CIfDef@tok))
  :named data_typing_intro_FStar.Attributes.CIfDef@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(35,4-35,11); use=FStar.Attributes.fsti(35,4-35,11)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Attributes.CInline FStar.Attributes.__internal_ocaml_attributes)
    :pattern
     ((HasTypeFuel @u0 FStar.Attributes.CInline FStar.Attributes.__internal_ocaml_attributes))
    :qid data_typing_intro_FStar.Attributes.CInline@tok))
  :named data_typing_intro_FStar.Attributes.CInline@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(67,4-67,10); use=FStar.Attributes.fsti(67,4-67,10)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Attributes.CMacro FStar.Attributes.__internal_ocaml_attributes)
    :pattern
     ((HasTypeFuel @u0 FStar.Attributes.CMacro FStar.Attributes.__internal_ocaml_attributes))
    :qid data_typing_intro_FStar.Attributes.CMacro@tok))
  :named data_typing_intro_FStar.Attributes.CMacro@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(69,4-69,13); use=FStar.Attributes.fsti(69,4-69,13)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Attributes.CNoInline FStar.Attributes.__internal_ocaml_attributes)
    :pattern
     ((HasTypeFuel @u0 FStar.Attributes.CNoInline FStar.Attributes.__internal_ocaml_attributes))
    :qid data_typing_intro_FStar.Attributes.CNoInline@tok))
  :named data_typing_intro_FStar.Attributes.CNoInline@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(50,4-50,13); use=FStar.Attributes.fsti(50,4-50,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Prims.string)
     (HasTypeFuel @u0 (FStar.Attributes.CPrologue @x1) FStar.Attributes.__internal_ocaml_attributes))
    :pattern
     ((HasTypeFuel @u0 (FStar.Attributes.CPrologue @x1) FStar.Attributes.__internal_ocaml_attributes))
    :qid data_typing_intro_FStar.Attributes.CPrologue@tok))
  :named data_typing_intro_FStar.Attributes.CPrologue@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(47,4-47,11); use=FStar.Attributes.fsti(47,4-47,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Prims.string)
     (HasTypeFuel @u0 (FStar.Attributes.Comment @x1) FStar.Attributes.__internal_ocaml_attributes))
    :pattern
     ((HasTypeFuel @u0 (FStar.Attributes.Comment @x1) FStar.Attributes.__internal_ocaml_attributes))
    :qid data_typing_intro_FStar.Attributes.Comment@tok))
  :named data_typing_intro_FStar.Attributes.Comment@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(43,4-43,6); use=FStar.Attributes.fsti(43,4-43,6)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Attributes.Gc FStar.Attributes.__internal_ocaml_attributes)
    :pattern ((HasTypeFuel @u0 FStar.Attributes.Gc FStar.Attributes.__internal_ocaml_attributes))
    :qid data_typing_intro_FStar.Attributes.Gc@tok))
  :named data_typing_intro_FStar.Attributes.Gc@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(32,4-32,19); use=FStar.Attributes.fsti(32,4-32,19)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Attributes.PpxDerivingShow FStar.Attributes.__internal_ocaml_attributes)
    :pattern
     ((HasTypeFuel @u0 FStar.Attributes.PpxDerivingShow FStar.Attributes.__internal_ocaml_attributes))
    :qid data_typing_intro_FStar.Attributes.PpxDerivingShow@tok))
  :named data_typing_intro_FStar.Attributes.PpxDerivingShow@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(33,4-33,27); use=FStar.Attributes.fsti(33,4-33,27)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Prims.string)
     (HasTypeFuel
      @u0
      (FStar.Attributes.PpxDerivingShowConstant @x1)
      FStar.Attributes.__internal_ocaml_attributes))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Attributes.PpxDerivingShowConstant @x1)
       FStar.Attributes.__internal_ocaml_attributes))
    :qid data_typing_intro_FStar.Attributes.PpxDerivingShowConstant@tok))
  :named data_typing_intro_FStar.Attributes.PpxDerivingShowConstant@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(34,4-34,21); use=FStar.Attributes.fsti(34,4-34,21)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel
     @u0
     FStar.Attributes.PpxDerivingYoJson
     FStar.Attributes.__internal_ocaml_attributes)
    :pattern
     ((HasTypeFuel
       @u0
       FStar.Attributes.PpxDerivingYoJson
       FStar.Attributes.__internal_ocaml_attributes))
    :qid data_typing_intro_FStar.Attributes.PpxDerivingYoJson@tok))
  :named data_typing_intro_FStar.Attributes.PpxDerivingYoJson@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(39,4-39,14); use=FStar.Attributes.fsti(39,4-39,14)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Attributes.Substitute FStar.Attributes.__internal_ocaml_attributes)
    :pattern
     ((HasTypeFuel @u0 FStar.Attributes.Substitute FStar.Attributes.__internal_ocaml_attributes))
    :qid data_typing_intro_FStar.Attributes.Substitute@tok))
  :named data_typing_intro_FStar.Attributes.Substitute@tok))
; Discriminator equation
;;; Fact-ids: Name FStar.Attributes.uu___is_PpxDerivingShowConstant; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(33,4-33,27); use=FStar.Attributes.fsti(33,4-33,27)
  (forall ((@x0 Term))
   (! (=
     (FStar.Attributes.uu___is_PpxDerivingShowConstant @x0)
     (BoxBool (is-FStar.Attributes.PpxDerivingShowConstant @x0)))
    :pattern ((FStar.Attributes.uu___is_PpxDerivingShowConstant @x0))
    :qid disc_equation_FStar.Attributes.PpxDerivingShowConstant))
  :named disc_equation_FStar.Attributes.PpxDerivingShowConstant))
; equality for proxy
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (= FStar.Attributes.CAbstractStruct@tok FStar.Attributes.CAbstractStruct)
  :named equality_tok_FStar.Attributes.CAbstractStruct@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (= FStar.Attributes.CIfDef@tok FStar.Attributes.CIfDef)
  :named equality_tok_FStar.Attributes.CIfDef@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (= FStar.Attributes.CInline@tok FStar.Attributes.CInline)
  :named equality_tok_FStar.Attributes.CInline@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (= FStar.Attributes.CMacro@tok FStar.Attributes.CMacro)
  :named equality_tok_FStar.Attributes.CMacro@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (= FStar.Attributes.CNoInline@tok FStar.Attributes.CNoInline)
  :named equality_tok_FStar.Attributes.CNoInline@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (= FStar.Attributes.Gc@tok FStar.Attributes.Gc) :named equality_tok_FStar.Attributes.Gc@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (= FStar.Attributes.PpxDerivingShow@tok FStar.Attributes.PpxDerivingShow)
  :named equality_tok_FStar.Attributes.PpxDerivingShow@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (= FStar.Attributes.PpxDerivingYoJson@tok FStar.Attributes.PpxDerivingYoJson)
  :named equality_tok_FStar.Attributes.PpxDerivingYoJson@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (= FStar.Attributes.Substitute@tok FStar.Attributes.Substitute)
  :named equality_tok_FStar.Attributes.Substitute@tok))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; inversion axiom
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(31,5-31,32); use=FStar.Attributes.fsti(31,5-31,32)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Attributes.__internal_ocaml_attributes)
     (or
      (is-FStar.Attributes.PpxDerivingShow @x1)
      (is-FStar.Attributes.PpxDerivingShowConstant @x1)
      (is-FStar.Attributes.PpxDerivingYoJson @x1)
      (is-FStar.Attributes.CInline @x1)
      (is-FStar.Attributes.Substitute @x1)
      (is-FStar.Attributes.Gc @x1)
      (is-FStar.Attributes.Comment @x1)
      (is-FStar.Attributes.CPrologue @x1)
      (is-FStar.Attributes.CEpilogue @x1)
      (is-FStar.Attributes.CConst @x1)
      (is-FStar.Attributes.CCConv @x1)
      (is-FStar.Attributes.CAbstractStruct @x1)
      (is-FStar.Attributes.CIfDef @x1)
      (is-FStar.Attributes.CMacro @x1)
      (is-FStar.Attributes.CNoInline @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Attributes.__internal_ocaml_attributes))
    :qid fuel_guarded_inversion_FStar.Attributes.__internal_ocaml_attributes))
  :named fuel_guarded_inversion_FStar.Attributes.__internal_ocaml_attributes))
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
; haseq for Tm_refine_bc20f546043cbc577e051a381f558945
;;; Fact-ids: Name FStar.Attributes.__proj__PpxDerivingShowConstant__item___0; Namespace FStar.Attributes
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_bc20f546043cbc577e051a381f558945))
   (Valid (Prims.hasEq U_zero FStar.Attributes.__internal_ocaml_attributes)))
  :named haseqTm_refine_bc20f546043cbc577e051a381f558945))
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (HasType FStar.Attributes.__internal_ocaml_attributes (Tm_type U_zero))
  :named kinding_FStar.Attributes.__internal_ocaml_attributes@tok))
; Projection inverse
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(60,4-60,10); use=FStar.Attributes.fsti(60,4-60,10)
  (forall ((@x0 Term))
   (! (= (FStar.Attributes.CCConv_@_0 (FStar.Attributes.CCConv @x0)) @x0)
    :pattern ((FStar.Attributes.CCConv @x0))
    :qid projection_inverse_FStar.Attributes.CCConv_@_0))
  :named projection_inverse_FStar.Attributes.CCConv_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(54,4-54,10); use=FStar.Attributes.fsti(54,4-54,10)
  (forall ((@x0 Term))
   (! (= (FStar.Attributes.CConst_@_0 (FStar.Attributes.CConst @x0)) @x0)
    :pattern ((FStar.Attributes.CConst @x0))
    :qid projection_inverse_FStar.Attributes.CConst_@_0))
  :named projection_inverse_FStar.Attributes.CConst_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(53,4-53,13); use=FStar.Attributes.fsti(53,4-53,13)
  (forall ((@x0 Term))
   (! (= (FStar.Attributes.CEpilogue_@_0 (FStar.Attributes.CEpilogue @x0)) @x0)
    :pattern ((FStar.Attributes.CEpilogue @x0))
    :qid projection_inverse_FStar.Attributes.CEpilogue_@_0))
  :named projection_inverse_FStar.Attributes.CEpilogue_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(50,4-50,13); use=FStar.Attributes.fsti(50,4-50,13)
  (forall ((@x0 Term))
   (! (= (FStar.Attributes.CPrologue_@_0 (FStar.Attributes.CPrologue @x0)) @x0)
    :pattern ((FStar.Attributes.CPrologue @x0))
    :qid projection_inverse_FStar.Attributes.CPrologue_@_0))
  :named projection_inverse_FStar.Attributes.CPrologue_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(47,4-47,11); use=FStar.Attributes.fsti(47,4-47,11)
  (forall ((@x0 Term))
   (! (= (FStar.Attributes.Comment_@_0 (FStar.Attributes.Comment @x0)) @x0)
    :pattern ((FStar.Attributes.Comment @x0))
    :qid projection_inverse_FStar.Attributes.Comment_@_0))
  :named projection_inverse_FStar.Attributes.Comment_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(33,4-33,27); use=FStar.Attributes.fsti(33,4-33,27)
  (forall ((@x0 Term))
   (! (=
     (FStar.Attributes.PpxDerivingShowConstant_@_0 (FStar.Attributes.PpxDerivingShowConstant @x0))
     @x0)
    :pattern ((FStar.Attributes.PpxDerivingShowConstant @x0))
    :qid projection_inverse_FStar.Attributes.PpxDerivingShowConstant_@_0))
  :named projection_inverse_FStar.Attributes.PpxDerivingShowConstant_@_0))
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
;;; Fact-ids: Name FStar.Attributes.__proj__PpxDerivingShowConstant__item___0; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(33,4-33,27); use=FStar.Attributes.fsti(33,4-33,27)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_bc20f546043cbc577e051a381f558945)
     (and
      (HasTypeFuel @u0 @x1 FStar.Attributes.__internal_ocaml_attributes)
      ;; def=FStar.Attributes.fsti(33,4-33,27); use=FStar.Attributes.fsti(33,4-33,27)
      (BoxBool_proj_0 (FStar.Attributes.uu___is_PpxDerivingShowConstant @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_bc20f546043cbc577e051a381f558945))
    :qid refinement_interpretation_Tm_refine_bc20f546043cbc577e051a381f558945))
  :named refinement_interpretation_Tm_refine_bc20f546043cbc577e051a381f558945))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.Attributes.__proj__PpxDerivingShowConstant__item___0; Namespace FStar.Attributes
(assert
 (! (HasType Tm_refine_bc20f546043cbc577e051a381f558945 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_bc20f546043cbc577e051a381f558945))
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
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(60,4-60,10); use=FStar.Attributes.fsti(60,4-60,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Attributes.CCConv @x1)
      FStar.Attributes.__internal_ocaml_attributes)
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.Attributes.CCConv @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Attributes.CCConv @x1)
       FStar.Attributes.__internal_ocaml_attributes))
    :qid subterm_ordering_FStar.Attributes.CCConv))
  :named subterm_ordering_FStar.Attributes.CCConv))
; subterm ordering
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(54,4-54,10); use=FStar.Attributes.fsti(54,4-54,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Attributes.CConst @x1)
      FStar.Attributes.__internal_ocaml_attributes)
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.Attributes.CConst @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Attributes.CConst @x1)
       FStar.Attributes.__internal_ocaml_attributes))
    :qid subterm_ordering_FStar.Attributes.CConst))
  :named subterm_ordering_FStar.Attributes.CConst))
; subterm ordering
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(53,4-53,13); use=FStar.Attributes.fsti(53,4-53,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Attributes.CEpilogue @x1)
      FStar.Attributes.__internal_ocaml_attributes)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.Attributes.CEpilogue @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Attributes.CEpilogue @x1)
       FStar.Attributes.__internal_ocaml_attributes))
    :qid subterm_ordering_FStar.Attributes.CEpilogue))
  :named subterm_ordering_FStar.Attributes.CEpilogue))
; subterm ordering
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(50,4-50,13); use=FStar.Attributes.fsti(50,4-50,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Attributes.CPrologue @x1)
      FStar.Attributes.__internal_ocaml_attributes)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.Attributes.CPrologue @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Attributes.CPrologue @x1)
       FStar.Attributes.__internal_ocaml_attributes))
    :qid subterm_ordering_FStar.Attributes.CPrologue))
  :named subterm_ordering_FStar.Attributes.CPrologue))
; subterm ordering
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(47,4-47,11); use=FStar.Attributes.fsti(47,4-47,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Attributes.Comment @x1)
      FStar.Attributes.__internal_ocaml_attributes)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.Attributes.Comment @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Attributes.Comment @x1)
       FStar.Attributes.__internal_ocaml_attributes))
    :qid subterm_ordering_FStar.Attributes.Comment))
  :named subterm_ordering_FStar.Attributes.Comment))
; subterm ordering
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(33,4-33,27); use=FStar.Attributes.fsti(33,4-33,27)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Attributes.PpxDerivingShowConstant @x1)
      FStar.Attributes.__internal_ocaml_attributes)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Attributes.PpxDerivingShowConstant @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Attributes.PpxDerivingShowConstant @x1)
       FStar.Attributes.__internal_ocaml_attributes))
    :qid subterm_ordering_FStar.Attributes.PpxDerivingShowConstant))
  :named subterm_ordering_FStar.Attributes.PpxDerivingShowConstant))
; free var typing
;;; Fact-ids: Name FStar.Attributes.uu___is_PpxDerivingShowConstant; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(33,4-33,27); use=FStar.Attributes.fsti(33,4-33,27)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Attributes.__internal_ocaml_attributes)
     (HasType (FStar.Attributes.uu___is_PpxDerivingShowConstant @x0) Prims.bool))
    :pattern ((FStar.Attributes.uu___is_PpxDerivingShowConstant @x0))
    :qid typing_FStar.Attributes.uu___is_PpxDerivingShowConstant))
  :named typing_FStar.Attributes.uu___is_PpxDerivingShowConstant))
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
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (HasType FStar.Attributes.CAbstractStruct@tok FStar.Attributes.__internal_ocaml_attributes)
  :named typing_tok_FStar.Attributes.CAbstractStruct@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (HasType FStar.Attributes.CIfDef@tok FStar.Attributes.__internal_ocaml_attributes)
  :named typing_tok_FStar.Attributes.CIfDef@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (HasType FStar.Attributes.CInline@tok FStar.Attributes.__internal_ocaml_attributes)
  :named typing_tok_FStar.Attributes.CInline@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (HasType FStar.Attributes.CMacro@tok FStar.Attributes.__internal_ocaml_attributes)
  :named typing_tok_FStar.Attributes.CMacro@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (HasType FStar.Attributes.CNoInline@tok FStar.Attributes.__internal_ocaml_attributes)
  :named typing_tok_FStar.Attributes.CNoInline@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (HasType FStar.Attributes.Gc@tok FStar.Attributes.__internal_ocaml_attributes)
  :named typing_tok_FStar.Attributes.Gc@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (HasType FStar.Attributes.PpxDerivingShow@tok FStar.Attributes.__internal_ocaml_attributes)
  :named typing_tok_FStar.Attributes.PpxDerivingShow@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (HasType FStar.Attributes.PpxDerivingYoJson@tok FStar.Attributes.__internal_ocaml_attributes)
  :named typing_tok_FStar.Attributes.PpxDerivingYoJson@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Attributes.__internal_ocaml_attributes; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShow; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingShowConstant; Namespace FStar.Attributes; Name FStar.Attributes.PpxDerivingYoJson; Namespace FStar.Attributes; Name FStar.Attributes.CInline; Namespace FStar.Attributes; Name FStar.Attributes.Substitute; Namespace FStar.Attributes; Name FStar.Attributes.Gc; Namespace FStar.Attributes; Name FStar.Attributes.Comment; Namespace FStar.Attributes; Name FStar.Attributes.CPrologue; Namespace FStar.Attributes; Name FStar.Attributes.CEpilogue; Namespace FStar.Attributes; Name FStar.Attributes.CConst; Namespace FStar.Attributes; Name FStar.Attributes.CCConv; Namespace FStar.Attributes; Name FStar.Attributes.CAbstractStruct; Namespace FStar.Attributes; Name FStar.Attributes.CIfDef; Namespace FStar.Attributes; Name FStar.Attributes.CMacro; Namespace FStar.Attributes; Name FStar.Attributes.CNoInline; Namespace FStar.Attributes
(assert
 (! (HasType FStar.Attributes.Substitute@tok FStar.Attributes.__internal_ocaml_attributes)
  :named typing_tok_FStar.Attributes.Substitute@tok))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Attributes.__internal_ocaml_attributes {PpxDerivingShowConstant? _}).
;   (* - Could not prove post-condition *) ~(PpxDerivingShowConstant? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__PpxDerivingShowConstant__item___0’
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
       (HasType @x0 Tm_refine_bc20f546043cbc577e051a381f558945)
       ;; def=FStar.Attributes.fsti(33,4-33,27); use=FStar.Attributes.fsti(33,4-33,27)
       (not
        ;; def=FStar.Attributes.fsti(33,4-33,27); use=FStar.Attributes.fsti(33,4-33,27)
        (BoxBool_proj_0 (FStar.Attributes.uu___is_PpxDerivingShowConstant @x0))))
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

; QUERY ID: (FStar.Attributes.__proj__PpxDerivingShowConstant__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Attributes.uu___is_Comment (Term) Term)
(declare-fun Tm_refine_65d8dd8d83843b4091d0eed7b95619fc () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Attributes.uu___is_Comment; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(47,4-47,11); use=FStar.Attributes.fsti(47,4-47,11)
  (forall ((@x0 Term))
   (! (= (FStar.Attributes.uu___is_Comment @x0) (BoxBool (is-FStar.Attributes.Comment @x0)))
    :pattern ((FStar.Attributes.uu___is_Comment @x0))
    :qid disc_equation_FStar.Attributes.Comment))
  :named disc_equation_FStar.Attributes.Comment))
; haseq for Tm_refine_65d8dd8d83843b4091d0eed7b95619fc
;;; Fact-ids: Name FStar.Attributes.__proj__Comment__item___0; Namespace FStar.Attributes
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_65d8dd8d83843b4091d0eed7b95619fc))
   (Valid (Prims.hasEq U_zero FStar.Attributes.__internal_ocaml_attributes)))
  :named haseqTm_refine_65d8dd8d83843b4091d0eed7b95619fc))
; refinement_interpretation
;;; Fact-ids: Name FStar.Attributes.__proj__Comment__item___0; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(47,4-47,11); use=FStar.Attributes.fsti(47,4-47,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_65d8dd8d83843b4091d0eed7b95619fc)
     (and
      (HasTypeFuel @u0 @x1 FStar.Attributes.__internal_ocaml_attributes)
      ;; def=FStar.Attributes.fsti(47,4-47,11); use=FStar.Attributes.fsti(47,4-47,11)
      (BoxBool_proj_0 (FStar.Attributes.uu___is_Comment @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_65d8dd8d83843b4091d0eed7b95619fc))
    :qid refinement_interpretation_Tm_refine_65d8dd8d83843b4091d0eed7b95619fc))
  :named refinement_interpretation_Tm_refine_65d8dd8d83843b4091d0eed7b95619fc))
; refinement kinding
;;; Fact-ids: Name FStar.Attributes.__proj__Comment__item___0; Namespace FStar.Attributes
(assert
 (! (HasType Tm_refine_65d8dd8d83843b4091d0eed7b95619fc (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_65d8dd8d83843b4091d0eed7b95619fc))
; free var typing
;;; Fact-ids: Name FStar.Attributes.uu___is_Comment; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(47,4-47,11); use=FStar.Attributes.fsti(47,4-47,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Attributes.__internal_ocaml_attributes)
     (HasType (FStar.Attributes.uu___is_Comment @x0) Prims.bool))
    :pattern ((FStar.Attributes.uu___is_Comment @x0))
    :qid typing_FStar.Attributes.uu___is_Comment))
  :named typing_FStar.Attributes.uu___is_Comment))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Attributes.__internal_ocaml_attributes {Comment? _}).
;   (* - Could not prove post-condition *) ~(Comment? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Comment__item___0’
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
       (HasType @x0 Tm_refine_65d8dd8d83843b4091d0eed7b95619fc)
       ;; def=FStar.Attributes.fsti(47,4-47,11); use=FStar.Attributes.fsti(47,4-47,11)
       (not
        ;; def=FStar.Attributes.fsti(47,4-47,11); use=FStar.Attributes.fsti(47,4-47,11)
        (BoxBool_proj_0 (FStar.Attributes.uu___is_Comment @x0))))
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

; QUERY ID: (FStar.Attributes.__proj__Comment__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Attributes.uu___is_CPrologue (Term) Term)
(declare-fun Tm_refine_0175e351cf87242d4c1ffd69c118281d () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Attributes.uu___is_CPrologue; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(50,4-50,13); use=FStar.Attributes.fsti(50,4-50,13)
  (forall ((@x0 Term))
   (! (= (FStar.Attributes.uu___is_CPrologue @x0) (BoxBool (is-FStar.Attributes.CPrologue @x0)))
    :pattern ((FStar.Attributes.uu___is_CPrologue @x0))
    :qid disc_equation_FStar.Attributes.CPrologue))
  :named disc_equation_FStar.Attributes.CPrologue))
; haseq for Tm_refine_0175e351cf87242d4c1ffd69c118281d
;;; Fact-ids: Name FStar.Attributes.__proj__CPrologue__item___0; Namespace FStar.Attributes
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0175e351cf87242d4c1ffd69c118281d))
   (Valid (Prims.hasEq U_zero FStar.Attributes.__internal_ocaml_attributes)))
  :named haseqTm_refine_0175e351cf87242d4c1ffd69c118281d))
; refinement_interpretation
;;; Fact-ids: Name FStar.Attributes.__proj__CPrologue__item___0; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(50,4-50,13); use=FStar.Attributes.fsti(50,4-50,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_0175e351cf87242d4c1ffd69c118281d)
     (and
      (HasTypeFuel @u0 @x1 FStar.Attributes.__internal_ocaml_attributes)
      ;; def=FStar.Attributes.fsti(50,4-50,13); use=FStar.Attributes.fsti(50,4-50,13)
      (BoxBool_proj_0 (FStar.Attributes.uu___is_CPrologue @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_0175e351cf87242d4c1ffd69c118281d))
    :qid refinement_interpretation_Tm_refine_0175e351cf87242d4c1ffd69c118281d))
  :named refinement_interpretation_Tm_refine_0175e351cf87242d4c1ffd69c118281d))
; refinement kinding
;;; Fact-ids: Name FStar.Attributes.__proj__CPrologue__item___0; Namespace FStar.Attributes
(assert
 (! (HasType Tm_refine_0175e351cf87242d4c1ffd69c118281d (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0175e351cf87242d4c1ffd69c118281d))
; free var typing
;;; Fact-ids: Name FStar.Attributes.uu___is_CPrologue; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(50,4-50,13); use=FStar.Attributes.fsti(50,4-50,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Attributes.__internal_ocaml_attributes)
     (HasType (FStar.Attributes.uu___is_CPrologue @x0) Prims.bool))
    :pattern ((FStar.Attributes.uu___is_CPrologue @x0))
    :qid typing_FStar.Attributes.uu___is_CPrologue))
  :named typing_FStar.Attributes.uu___is_CPrologue))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Attributes.__internal_ocaml_attributes {CPrologue? _}).
;   (* - Could not prove post-condition *) ~(CPrologue? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__CPrologue__item___0’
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
       (HasType @x0 Tm_refine_0175e351cf87242d4c1ffd69c118281d)
       ;; def=FStar.Attributes.fsti(50,4-50,13); use=FStar.Attributes.fsti(50,4-50,13)
       (not
        ;; def=FStar.Attributes.fsti(50,4-50,13); use=FStar.Attributes.fsti(50,4-50,13)
        (BoxBool_proj_0 (FStar.Attributes.uu___is_CPrologue @x0))))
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

; QUERY ID: (FStar.Attributes.__proj__CPrologue__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Attributes.uu___is_CEpilogue (Term) Term)
(declare-fun Tm_refine_2ef021290f2c4525f88b861d7725ce44 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Attributes.uu___is_CEpilogue; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(53,4-53,13); use=FStar.Attributes.fsti(53,4-53,13)
  (forall ((@x0 Term))
   (! (= (FStar.Attributes.uu___is_CEpilogue @x0) (BoxBool (is-FStar.Attributes.CEpilogue @x0)))
    :pattern ((FStar.Attributes.uu___is_CEpilogue @x0))
    :qid disc_equation_FStar.Attributes.CEpilogue))
  :named disc_equation_FStar.Attributes.CEpilogue))
; haseq for Tm_refine_2ef021290f2c4525f88b861d7725ce44
;;; Fact-ids: Name FStar.Attributes.__proj__CEpilogue__item___0; Namespace FStar.Attributes
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_2ef021290f2c4525f88b861d7725ce44))
   (Valid (Prims.hasEq U_zero FStar.Attributes.__internal_ocaml_attributes)))
  :named haseqTm_refine_2ef021290f2c4525f88b861d7725ce44))
; refinement_interpretation
;;; Fact-ids: Name FStar.Attributes.__proj__CEpilogue__item___0; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(53,4-53,13); use=FStar.Attributes.fsti(53,4-53,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_2ef021290f2c4525f88b861d7725ce44)
     (and
      (HasTypeFuel @u0 @x1 FStar.Attributes.__internal_ocaml_attributes)
      ;; def=FStar.Attributes.fsti(53,4-53,13); use=FStar.Attributes.fsti(53,4-53,13)
      (BoxBool_proj_0 (FStar.Attributes.uu___is_CEpilogue @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_2ef021290f2c4525f88b861d7725ce44))
    :qid refinement_interpretation_Tm_refine_2ef021290f2c4525f88b861d7725ce44))
  :named refinement_interpretation_Tm_refine_2ef021290f2c4525f88b861d7725ce44))
; refinement kinding
;;; Fact-ids: Name FStar.Attributes.__proj__CEpilogue__item___0; Namespace FStar.Attributes
(assert
 (! (HasType Tm_refine_2ef021290f2c4525f88b861d7725ce44 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_2ef021290f2c4525f88b861d7725ce44))
; free var typing
;;; Fact-ids: Name FStar.Attributes.uu___is_CEpilogue; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(53,4-53,13); use=FStar.Attributes.fsti(53,4-53,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Attributes.__internal_ocaml_attributes)
     (HasType (FStar.Attributes.uu___is_CEpilogue @x0) Prims.bool))
    :pattern ((FStar.Attributes.uu___is_CEpilogue @x0))
    :qid typing_FStar.Attributes.uu___is_CEpilogue))
  :named typing_FStar.Attributes.uu___is_CEpilogue))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Attributes.__internal_ocaml_attributes {CEpilogue? _}).
;   (* - Could not prove post-condition *) ~(CEpilogue? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__CEpilogue__item___0’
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
       (HasType @x0 Tm_refine_2ef021290f2c4525f88b861d7725ce44)
       ;; def=FStar.Attributes.fsti(53,4-53,13); use=FStar.Attributes.fsti(53,4-53,13)
       (not
        ;; def=FStar.Attributes.fsti(53,4-53,13); use=FStar.Attributes.fsti(53,4-53,13)
        (BoxBool_proj_0 (FStar.Attributes.uu___is_CEpilogue @x0))))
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

; QUERY ID: (FStar.Attributes.__proj__CEpilogue__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Attributes.uu___is_CConst (Term) Term)
(declare-fun Tm_refine_170d8c8be9250274534e64f6d4fd41a0 () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Attributes.uu___is_CConst; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(54,4-54,10); use=FStar.Attributes.fsti(54,4-54,10)
  (forall ((@x0 Term))
   (! (= (FStar.Attributes.uu___is_CConst @x0) (BoxBool (is-FStar.Attributes.CConst @x0)))
    :pattern ((FStar.Attributes.uu___is_CConst @x0))
    :qid disc_equation_FStar.Attributes.CConst))
  :named disc_equation_FStar.Attributes.CConst))
; haseq for Tm_refine_170d8c8be9250274534e64f6d4fd41a0
;;; Fact-ids: Name FStar.Attributes.__proj__CConst__item___0; Namespace FStar.Attributes
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_170d8c8be9250274534e64f6d4fd41a0))
   (Valid (Prims.hasEq U_zero FStar.Attributes.__internal_ocaml_attributes)))
  :named haseqTm_refine_170d8c8be9250274534e64f6d4fd41a0))
; refinement_interpretation
;;; Fact-ids: Name FStar.Attributes.__proj__CConst__item___0; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(54,4-54,10); use=FStar.Attributes.fsti(54,4-54,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_170d8c8be9250274534e64f6d4fd41a0)
     (and
      (HasTypeFuel @u0 @x1 FStar.Attributes.__internal_ocaml_attributes)
      ;; def=FStar.Attributes.fsti(54,4-54,10); use=FStar.Attributes.fsti(54,4-54,10)
      (BoxBool_proj_0 (FStar.Attributes.uu___is_CConst @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_170d8c8be9250274534e64f6d4fd41a0))
    :qid refinement_interpretation_Tm_refine_170d8c8be9250274534e64f6d4fd41a0))
  :named refinement_interpretation_Tm_refine_170d8c8be9250274534e64f6d4fd41a0))
; refinement kinding
;;; Fact-ids: Name FStar.Attributes.__proj__CConst__item___0; Namespace FStar.Attributes
(assert
 (! (HasType Tm_refine_170d8c8be9250274534e64f6d4fd41a0 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_170d8c8be9250274534e64f6d4fd41a0))
; free var typing
;;; Fact-ids: Name FStar.Attributes.uu___is_CConst; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(54,4-54,10); use=FStar.Attributes.fsti(54,4-54,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Attributes.__internal_ocaml_attributes)
     (HasType (FStar.Attributes.uu___is_CConst @x0) Prims.bool))
    :pattern ((FStar.Attributes.uu___is_CConst @x0))
    :qid typing_FStar.Attributes.uu___is_CConst))
  :named typing_FStar.Attributes.uu___is_CConst))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Attributes.__internal_ocaml_attributes {CConst? _}).
;   (* - Could not prove post-condition *) ~(CConst? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__CConst__item___0’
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
       (HasType @x0 Tm_refine_170d8c8be9250274534e64f6d4fd41a0)
       ;; def=FStar.Attributes.fsti(54,4-54,10); use=FStar.Attributes.fsti(54,4-54,10)
       (not
        ;; def=FStar.Attributes.fsti(54,4-54,10); use=FStar.Attributes.fsti(54,4-54,10)
        (BoxBool_proj_0 (FStar.Attributes.uu___is_CConst @x0))))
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

; QUERY ID: (FStar.Attributes.__proj__CConst__item___0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Attributes.uu___is_CCConv (Term) Term)
(declare-fun Tm_refine_446d9c4f0bd59e4fd55eae5447f4bd0d () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Attributes.uu___is_CCConv; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(60,4-60,10); use=FStar.Attributes.fsti(60,4-60,10)
  (forall ((@x0 Term))
   (! (= (FStar.Attributes.uu___is_CCConv @x0) (BoxBool (is-FStar.Attributes.CCConv @x0)))
    :pattern ((FStar.Attributes.uu___is_CCConv @x0))
    :qid disc_equation_FStar.Attributes.CCConv))
  :named disc_equation_FStar.Attributes.CCConv))
; haseq for Tm_refine_446d9c4f0bd59e4fd55eae5447f4bd0d
;;; Fact-ids: Name FStar.Attributes.__proj__CCConv__item___0; Namespace FStar.Attributes
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_446d9c4f0bd59e4fd55eae5447f4bd0d))
   (Valid (Prims.hasEq U_zero FStar.Attributes.__internal_ocaml_attributes)))
  :named haseqTm_refine_446d9c4f0bd59e4fd55eae5447f4bd0d))
; refinement_interpretation
;;; Fact-ids: Name FStar.Attributes.__proj__CCConv__item___0; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(60,4-60,10); use=FStar.Attributes.fsti(60,4-60,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_446d9c4f0bd59e4fd55eae5447f4bd0d)
     (and
      (HasTypeFuel @u0 @x1 FStar.Attributes.__internal_ocaml_attributes)
      ;; def=FStar.Attributes.fsti(60,4-60,10); use=FStar.Attributes.fsti(60,4-60,10)
      (BoxBool_proj_0 (FStar.Attributes.uu___is_CCConv @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_446d9c4f0bd59e4fd55eae5447f4bd0d))
    :qid refinement_interpretation_Tm_refine_446d9c4f0bd59e4fd55eae5447f4bd0d))
  :named refinement_interpretation_Tm_refine_446d9c4f0bd59e4fd55eae5447f4bd0d))
; refinement kinding
;;; Fact-ids: Name FStar.Attributes.__proj__CCConv__item___0; Namespace FStar.Attributes
(assert
 (! (HasType Tm_refine_446d9c4f0bd59e4fd55eae5447f4bd0d (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_446d9c4f0bd59e4fd55eae5447f4bd0d))
; free var typing
;;; Fact-ids: Name FStar.Attributes.uu___is_CCConv; Namespace FStar.Attributes
(assert
 (! ;; def=FStar.Attributes.fsti(60,4-60,10); use=FStar.Attributes.fsti(60,4-60,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Attributes.__internal_ocaml_attributes)
     (HasType (FStar.Attributes.uu___is_CCConv @x0) Prims.bool))
    :pattern ((FStar.Attributes.uu___is_CCConv @x0))
    :qid typing_FStar.Attributes.uu___is_CCConv))
  :named typing_FStar.Attributes.uu___is_CCConv))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Attributes.__internal_ocaml_attributes {CCConv? _}).
;   (* - Could not prove post-condition *) ~(CCConv? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__CCConv__item___0’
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
       (HasType @x0 Tm_refine_446d9c4f0bd59e4fd55eae5447f4bd0d)
       ;; def=FStar.Attributes.fsti(60,4-60,10); use=FStar.Attributes.fsti(60,4-60,10)
       (not
        ;; def=FStar.Attributes.fsti(60,4-60,10); use=FStar.Attributes.fsti(60,4-60,10)
        (BoxBool_proj_0 (FStar.Attributes.uu___is_CCConv @x0))))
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

; QUERY ID: (FStar.Attributes.__proj__CCConv__item___0, 1)
; STATUS: unsat
