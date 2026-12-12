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

(declare-fun FStar.BitVector.bv_t (Term) Term)
(declare-fun FStar.BitVector.elem_vec (Term Term) Term)
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.create (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.Seq.Base.upd (Universe Term Term Term Term) Term)
(declare-fun FStar.UInt.fits (Term Term) Term)
(declare-fun FStar.UInt.max_int (Term) Term)
(declare-fun FStar.UInt.min_int (Term) Term)
(declare-fun FStar.UInt.pow2_n (Term Term) Term)
(declare-fun FStar.UInt.size (Term Term) Term)
(declare-fun FStar.UInt.to_vec (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.UInt.to_vec.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.UInt.uint_t (Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Modulus (Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.pow2 (Term) Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
(declare-fun Tm_refine_0817137556c8403efcddf9d82e1767c5 (Universe Term Term) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_150c87740acaa31f788a9e84dd5820c2 (Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd (Universe Term Term Term) Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
(declare-fun Tm_refine_f13070840248fced9d9d60d77bdae3ec (Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt.to_vec @x0 @x1) (FStar.UInt.to_vec.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.UInt.to_vec @x0 @x1))
    :qid @fuel_correspondence_FStar.UInt.to_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.UInt.to_vec.fuel_instrumented))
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
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.to_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
     (FStar.UInt.to_vec.fuel_instrumented ZFuel @x1 @x2))
    :pattern ((FStar.UInt.to_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid @fuel_irrelevance_FStar.UInt.to_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.UInt.to_vec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (= (Prims.pow2.fuel_instrumented (SFuel @u0) @x1) (Prims.pow2.fuel_instrumented ZFuel @x1))
    :pattern ((Prims.pow2.fuel_instrumented (SFuel @u0) @x1))
    :qid @fuel_irrelevance_Prims.pow2.fuel_instrumented))
  :named @fuel_irrelevance_Prims.pow2.fuel_instrumented))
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
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid constructor_distinct_FStar.Seq.Base.seq))
  :named constructor_distinct_FStar.Seq.Base.seq))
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
; Equation for FStar.BitVector.bv_t
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,5-31,9); use=FStar.BitVector.fsti(31,5-31,9)
  (forall ((@x0 Term))
   (! (= (FStar.BitVector.bv_t @x0) (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0))
    :pattern ((FStar.BitVector.bv_t @x0))
    :qid equation_FStar.BitVector.bv_t))
  :named equation_FStar.BitVector.bv_t))
; Equation for FStar.BitVector.elem_vec
;;; Fact-ids: Name FStar.BitVector.elem_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(39,4-39,12); use=FStar.BitVector.fsti(39,4-39,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.BitVector.elem_vec @x0 @x1)
     (FStar.Seq.Base.upd
      U_zero
      Prims.bool
      (FStar.Seq.Base.create U_zero Prims.bool @x0 (BoxBool false))
      @x1
      (BoxBool true)))
    :pattern ((FStar.BitVector.elem_vec @x0 @x1))
    :qid equation_FStar.BitVector.elem_vec))
  :named equation_FStar.BitVector.elem_vec))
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
; Equation for FStar.UInt.pow2_n
;;; Fact-ids: Name FStar.UInt.pow2_n; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(59,4-59,10); use=FStar.UInt.fsti(59,4-59,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt.pow2_n @x0 @x1) (Prims.pow2 @x1))
    :pattern ((FStar.UInt.pow2_n @x0 @x1))
    :qid equation_FStar.UInt.pow2_n))
  :named equation_FStar.UInt.pow2_n))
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
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; Equation for Prims.nonzero
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (= Prims.nonzero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f) :named equation_Prims.nonzero))
; Equation for Prims.pos
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (= Prims.pos Tm_refine_774ba3f728d91ead8ef40be66c9802e5) :named equation_Prims.pos))
; Equation for fuel-instrumented recursive function: FStar.UInt.to_vec
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.nat) (HasType @x2 (FStar.UInt.uint_t @x1)))
     (=
      (FStar.UInt.to_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
      (let ((@lb3 (Prims.op_Equality Prims.int @x1 (BoxInt 0))))
       (ite
        (= @lb3 (BoxBool true))
        (FStar.Seq.Base.empty U_zero Prims.bool)
        (FStar.Seq.Base.append
         U_zero
         Prims.bool
         (FStar.UInt.to_vec.fuel_instrumented
          @u0
          (Prims.op_Subtraction @x1 (BoxInt 1))
          (Prims.op_Division @x2 (BoxInt 2)))
         (FStar.Seq.Base.create
          U_zero
          Prims.bool
          (BoxInt 1)
          (Prims.op_Equality Prims.int (Prims.op_Modulus @x2 (BoxInt 2)) (BoxInt 1))))))))
    :weight 0
    :pattern ((FStar.UInt.to_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid equation_with_fuel_FStar.UInt.to_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.UInt.to_vec.fuel_instrumented))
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
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named function_token_typing_Prims.nonzero))
; function token typing
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named function_token_typing_Prims.pos))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; haseq for Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; haseq for Tm_refine_0817137556c8403efcddf9d82e1767c5
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_upd; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(117,46-117,67); use=FStar.Seq.Base.fsti(117,46-117,67)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x2))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x1 @x2))))
    :qid haseqTm_refine_0817137556c8403efcddf9d82e1767c5))
  :named haseqTm_refine_0817137556c8403efcddf9d82e1767c5))
; haseq for Tm_refine_0ce91af3d6762ea7d913b870f9e33a01
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1))))
    :qid haseqTm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named haseqTm_refine_0ce91af3d6762ea7d913b870f9e33a01))
; haseq for Tm_refine_150c87740acaa31f788a9e84dd5820c2
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,21-31,51); use=FStar.BitVector.fsti(31,21-31,51)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero Prims.bool))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0))))
    :qid haseqTm_refine_150c87740acaa31f788a9e84dd5820c2))
  :named haseqTm_refine_150c87740acaa31f788a9e84dd5820c2))
; haseq for Tm_refine_160fe7faad9a466b3cae8455bac5be60
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))))
    :qid haseqTm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named haseqTm_refine_160fe7faad9a466b3cae8455bac5be60))
; haseq for Tm_refine_444061fd0bd0053c4f27fa233082c9ca
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(153,57-153,107); use=FStar.Seq.Base.fsti(153,57-153,107)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_444061fd0bd0053c4f27fa233082c9ca))
  :named haseqTm_refine_444061fd0bd0053c4f27fa233082c9ca))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_upd2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(143,74-143,101); use=FStar.Seq.Base.fsti(143,74-143,101)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
  :named haseqTm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
; haseq for Tm_refine_774ba3f728d91ead8ef40be66c9802e5
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_774ba3f728d91ead8ef40be66c9802e5))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_c1424615841f28cac7fc34e92b7ff33c
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))))
    :qid haseqTm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named haseqTm_refine_c1424615841f28cac7fc34e92b7ff33c))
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
; Lemma: FStar.Seq.Base.hasEq_lemma
;;; Fact-ids: Name FStar.Seq.Base.hasEq_lemma; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      ;; def=FStar.Seq.Base.fsti(163,43-163,52); use=FStar.Seq.Base.fsti(163,43-163,52)
      (Valid
       ;; def=FStar.Seq.Base.fsti(163,43-163,52); use=FStar.Seq.Base.fsti(163,43-163,52)
       (Prims.hasEq @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(163,63-163,78); use=FStar.Seq.Base.fsti(163,63-163,78)
     (Valid
      ;; def=FStar.Seq.Base.fsti(163,63-163,78); use=FStar.Seq.Base.fsti(163,63-163,78)
      (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1)))
    :qid lemma_FStar.Seq.Base.hasEq_lemma))
  :named lemma_FStar.Seq.Base.hasEq_lemma))
; Lemma: FStar.Seq.Base.lemma_create_len
;;; Fact-ids: Name FStar.Seq.Base.lemma_create_len; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.nat) (HasType @x3 @x1))
     ;; def=FStar.Seq.Base.fsti(94,11-94,36); use=FStar.Seq.Base.fsti(94,11-94,36)
     (= (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3)) @x2))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_create_len))
  :named lemma_FStar.Seq.Base.lemma_create_len))
; Lemma: FStar.Seq.Base.lemma_index_app1
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app1; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     ;; def=FStar.Seq.Base.fsti(150,11-150,49); use=FStar.Seq.Base.fsti(150,11-150,49)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4)
      (FStar.Seq.Base.index @u0 @x1 @x2 @x4)))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.lemma_index_app1))
  :named lemma_FStar.Seq.Base.lemma_index_app1))
; Lemma: FStar.Seq.Base.lemma_index_app2
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3)))
     ;; def=FStar.Seq.Base.fsti(155,11-155,63); use=FStar.Seq.Base.fsti(155,11-155,63)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4)
      (FStar.Seq.Base.index
       @u0
       @x1
       @x3
       (Prims.op_Subtraction @x4 (FStar.Seq.Base.length @u0 @x1 @x2)))))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.lemma_index_app2))
  :named lemma_FStar.Seq.Base.lemma_index_app2))
; Lemma: FStar.Seq.Base.lemma_index_create
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_create; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2)))
     ;; def=FStar.Seq.Base.fsti(135,11-135,38); use=FStar.Seq.Base.fsti(135,11-135,38)
     (= (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3) @x4) @x3))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.lemma_index_create))
  :named lemma_FStar.Seq.Base.lemma_index_create))
; Lemma: FStar.Seq.Base.lemma_index_upd1
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_upd1; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
      (HasType @x4 @x1))
     ;; def=FStar.Seq.Base.fsti(140,11-140,37); use=FStar.Seq.Base.fsti(140,11-140,37)
     (= (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4) @x3) @x4))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4) @x3))
    :qid lemma_FStar.Seq.Base.lemma_index_upd1))
  :named lemma_FStar.Seq.Base.lemma_index_upd1))
; Lemma: FStar.Seq.Base.lemma_index_upd2
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_upd2; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
      (HasType @x4 @x1)
      (HasType @x5 (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u0 @x3 @x1 @x2)))
     ;; def=FStar.Seq.Base.fsti(145,11-145,45); use=FStar.Seq.Base.fsti(145,11-145,45)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4) @x5)
      (FStar.Seq.Base.index @u0 @x1 @x2 @x5)))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4) @x5))
    :qid lemma_FStar.Seq.Base.lemma_index_upd2))
  :named lemma_FStar.Seq.Base.lemma_index_upd2))
; Lemma: FStar.Seq.Base.lemma_len_append
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_append; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(124,11-124,58); use=FStar.Seq.Base.fsti(124,11-124,58)
     (=
      (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3))
      (Prims.op_Addition (FStar.Seq.Base.length @u0 @x1 @x2) (FStar.Seq.Base.length @u0 @x1 @x3))))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_len_append))
  :named lemma_FStar.Seq.Base.lemma_len_append))
; Lemma: FStar.Seq.Base.lemma_len_upd
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_upd; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x2 @x1)))
     ;; def=FStar.Seq.Base.fsti(119,11-119,42); use=FStar.Seq.Base.fsti(119,11-119,42)
     (=
      (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x4 @x2 @x3))
      (FStar.Seq.Base.length @u0 @x1 @x4)))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x4 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_len_upd))
  :named lemma_FStar.Seq.Base.lemma_len_upd))
; Lemma: FStar.UInt.pow2_values
;;; Fact-ids: Name FStar.UInt.pow2_values; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (let ((@lb1 @x0))
      (ite
       (= @lb1 (BoxInt 0))
       ;; def=FStar.UInt.fsti(27,11-27,14); use=FStar.UInt.fst(24,4-24,15)
       (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 1))
       (ite
        (= @lb1 (BoxInt 1))
        ;; def=FStar.UInt.fsti(28,11-28,14); use=FStar.UInt.fst(24,4-24,15)
        (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2))
        (ite
         (= @lb1 (BoxInt 8))
         ;; def=FStar.UInt.fsti(29,11-29,16); use=FStar.UInt.fst(24,4-24,15)
         (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 256))
         (ite
          (= @lb1 (BoxInt 16))
          ;; def=FStar.UInt.fsti(30,11-30,18); use=FStar.UInt.fst(24,4-24,15)
          (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 65536))
          (ite
           (= @lb1 (BoxInt 31))
           ;; def=FStar.UInt.fsti(31,11-31,23); use=FStar.UInt.fst(24,4-24,15)
           (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2147483648))
           (ite
            (= @lb1 (BoxInt 32))
            ;; def=FStar.UInt.fsti(32,11-32,23); use=FStar.UInt.fst(24,4-24,15)
            (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 4294967296))
            (ite
             (= @lb1 (BoxInt 63))
             ;; def=FStar.UInt.fsti(33,11-33,32); use=FStar.UInt.fst(24,4-24,15)
             (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 9223372036854775808))
             (ite
              (= @lb1 (BoxInt 64))
              ;; def=FStar.UInt.fsti(34,11-34,33); use=FStar.UInt.fst(24,4-24,15)
              (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 18446744073709551616))
              (implies
               (= @lb1 (BoxInt 128))
               ;; def=FStar.UInt.fsti(35,12-35,49); use=FStar.UInt.fst(24,4-24,15)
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
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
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
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_upd; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(117,46-117,67); use=FStar.Seq.Base.fsti(117,46-117,67)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x4))
      ;; def=FStar.Seq.Base.fsti(117,54-117,66); use=FStar.Seq.Base.fsti(117,54-117,66)
      (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_0817137556c8403efcddf9d82e1767c5))
  :named refinement_interpretation_Tm_refine_0817137556c8403efcddf9d82e1767c5))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Base.fsti(46,37-46,47); use=FStar.Seq.Base.fsti(46,37-46,47)
      (= (FStar.Seq.Base.length @u2 @x3 @x1) (BoxInt 0))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named refinement_interpretation_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
; refinement_interpretation
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,21-31,51); use=FStar.BitVector.fsti(31,21-31,51)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero Prims.bool))
      ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BitVector.fsti(31,36-31,50)
      (= (FStar.Seq.Base.length U_zero Prims.bool @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x2)))
    :qid refinement_interpretation_Tm_refine_150c87740acaa31f788a9e84dd5820c2))
  :named refinement_interpretation_Tm_refine_150c87740acaa31f788a9e84dd5820c2))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Base.fsti(32,40-32,52)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named refinement_interpretation_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(153,57-153,107); use=FStar.Seq.Base.fsti(153,57-153,107)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(153,63-153,88); use=FStar.Seq.Base.fsti(153,63-153,88)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (Prims.op_Addition (FStar.Seq.Base.length @u2 @x3 @x4) (FStar.Seq.Base.length @u2 @x3 @x5))))
      ;; def=FStar.Seq.Base.fsti(153,92-153,106); use=FStar.Seq.Base.fsti(153,92-153,106)
      (<= (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)) (BoxInt_proj_0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
  :named refinement_interpretation_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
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
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_upd2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(143,74-143,101); use=FStar.Seq.Base.fsti(143,74-143,101)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(143,80-143,84); use=FStar.Seq.Base.fsti(143,80-143,84)
      (not (= @x1 @x3))
      ;; def=FStar.Seq.Base.fsti(143,88-143,100); use=FStar.Seq.Base.fsti(143,88-143,100)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
  :named refinement_interpretation_Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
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
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(36,48-36,55); use=FStar.Seq.Base.fsti(36,48-36,55)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2)))
    :qid refinement_interpretation_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_interpretation_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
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
; refinement kinding
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_upd; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(117,46-117,67); use=FStar.Seq.Base.fsti(117,46-117,67)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0817137556c8403efcddf9d82e1767c5))
  :named refinement_kinding_Tm_refine_0817137556c8403efcddf9d82e1767c5))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named refinement_kinding_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
; refinement kinding
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,21-31,51); use=FStar.BitVector.fsti(31,21-31,51)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_150c87740acaa31f788a9e84dd5820c2))
  :named refinement_kinding_Tm_refine_150c87740acaa31f788a9e84dd5820c2))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(153,57-153,107); use=FStar.Seq.Base.fsti(153,57-153,107)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
  :named refinement_kinding_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_upd2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(143,74-143,101); use=FStar.Seq.Base.fsti(143,74-143,101)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
  :named refinement_kinding_Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
; refinement kinding
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Tm_refine_774ba3f728d91ead8ef40be66c9802e5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
; refinement kinding
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.nat) (HasType @x2 (FStar.UInt.uint_t @x1)))
     (HasType (FStar.UInt.to_vec.fuel_instrumented @u0 @x1 @x2) (FStar.BitVector.bv_t @x1)))
    :pattern ((FStar.UInt.to_vec.fuel_instrumented @u0 @x1 @x2))
    :qid token_correspondence_FStar.UInt.to_vec.fuel_instrumented))
  :named token_correspondence_FStar.UInt.to_vec.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasType @x1 Prims.nat) (HasType (Prims.pow2.fuel_instrumented @u0 @x1) Prims.pos))
    :pattern ((Prims.pow2.fuel_instrumented @u0 @x1))
    :qid token_correspondence_Prims.pow2.fuel_instrumented))
  :named token_correspondence_Prims.pow2.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,5-31,9); use=FStar.BitVector.fsti(31,5-31,9)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.BitVector.bv_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.BitVector.bv_t @x0))
    :qid typing_FStar.BitVector.bv_t))
  :named typing_FStar.BitVector.bv_t))
; free var typing
;;; Fact-ids: Name FStar.BitVector.elem_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(39,4-39,12); use=FStar.BitVector.fsti(39,4-39,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     (HasType (FStar.BitVector.elem_vec @x0 @x1) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.elem_vec @x0 @x1))
    :qid typing_FStar.BitVector.elem_vec))
  :named typing_FStar.BitVector.elem_vec))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.append; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(58,4-58,10); use=FStar.Seq.Base.fsti(58,4-58,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.append @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.append @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.append))
  :named typing_FStar.Seq.Base.append))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.create; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(34,4-34,10); use=FStar.Seq.Base.fsti(34,4-34,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.nat) (HasType @x3 @x1))
     (HasType (FStar.Seq.Base.create @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.create @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.create))
  :named typing_FStar.Seq.Base.create))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,4-46,9); use=FStar.Seq.Base.fsti(46,4-46,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.Seq.Base.empty @u0 @x1) (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1)))
    :pattern ((FStar.Seq.Base.empty @u0 @x1))
    :qid typing_FStar.Seq.Base.empty))
  :named typing_FStar.Seq.Base.empty))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,4-32,9); use=FStar.Seq.Base.fsti(32,4-32,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     (HasType (FStar.Seq.Base.index @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.Seq.Base.index @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.index))
  :named typing_FStar.Seq.Base.index))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.length; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(26,4-26,10); use=FStar.Seq.Base.fsti(26,4-26,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.length @u0 @x1 @x2) Prims.nat))
    :pattern ((FStar.Seq.Base.length @u0 @x1 @x2))
    :qid typing_FStar.Seq.Base.length))
  :named typing_FStar.Seq.Base.length))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Seq.Base.seq @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid typing_FStar.Seq.Base.seq))
  :named typing_FStar.Seq.Base.seq))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.upd; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(56,4-56,7); use=FStar.Seq.Base.fsti(56,4-56,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType (FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Seq.Base.upd))
  :named typing_FStar.Seq.Base.upd))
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
;;; Fact-ids: Name FStar.UInt.pow2_n; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(59,4-59,10); use=FStar.UInt.fsti(59,4-59,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     (HasType (FStar.UInt.pow2_n @x0 @x1) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.pow2_n @x0 @x1))
    :qid typing_FStar.UInt.pow2_n))
  :named typing_FStar.UInt.pow2_n))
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
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.to_vec @x0 @x1) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.UInt.to_vec @x0 @x1))
    :qid typing_FStar.UInt.to_vec))
  :named typing_FStar.UInt.to_vec))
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
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named typing_Prims.nonzero))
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
; free var typing
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 @x0))
     (HasType (Prims.op_Equality @x0 @x1 @x2) Prims.bool))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid typing_Prims.op_Equality))
  :named typing_Prims.op_Equality))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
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
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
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
 (! ;; def=FStar.UInt.fsti(251,18-251,22); use=FStar.UInt.fsti(251,2-251,7)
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


; Encoding query formula : forall (n: Prims.pos) (p: Prims.nat{p < n}) (i: Prims.nat{i < n}) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (n > 0 ==> n >= 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (forall (any_result: FStar.BitVector.bv_t n).
;           FStar.UInt.to_vec (FStar.UInt.pow2_n p) == any_result ==>
;           (forall (return_val: FStar.BitVector.bv_t n).
;               return_val == FStar.UInt.to_vec (FStar.UInt.pow2_n p) ==>
;               FStar.UInt.to_vec (FStar.UInt.pow2_n p) == return_val ==>
;               (i < n ==> i < FStar.Seq.Base.length (FStar.UInt.to_vec (FStar.UInt.pow2_n p))) /\
;               (forall (any_result: i: Prims.nat{i < n}).
;                   i == any_result ==>
;                   (forall (any_result: Prims.bool).
;                       FStar.Seq.Base.index (FStar.UInt.to_vec (FStar.UInt.pow2_n p)) i == any_result ==>
;                       n - p - 1 >= 0 /\ n - p - 1 < n /\
;                       (forall (return_val: i: Prims.nat{i < n}).
;                           return_val == n - p - 1 ==>
;                           (forall (any_result: FStar.BitVector.bv_t n).
;                               FStar.BitVector.elem_vec (n - p - 1) == any_result ==>
;                               (forall (return_val: FStar.BitVector.bv_t n).
;                                   return_val == FStar.BitVector.elem_vec (n - p - 1) ==>
;                                   FStar.BitVector.elem_vec (n - p - 1) == return_val ==>
;                                   i < n ==>
;                                   i < FStar.Seq.Base.length (FStar.BitVector.elem_vec (n - p - 1))))
;                       ))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.pow2_to_vec_lemma’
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
   ;; def=FStar.UInt.fsti(250,0-253,49); use=FStar.UInt.fsti(250,0-253,49)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.pos)
       (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
       (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
       (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(252,17-252,83)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(252,40-252,41)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(252,40-252,41)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(252,40-252,41)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(252,17-252,83)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.pos)
           ;; def=FStar.UInt.fsti(181,17-250,25); use=FStar.UInt.fsti(252,17-252,83)
           (= @x0 @x4))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(252,17-252,83)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 (FStar.BitVector.bv_t @x0))
              ;; def=FStar.UInt.fsti(181,45-252,45); use=FStar.UInt.fsti(252,23-252,45)
              (= (FStar.UInt.to_vec @x0 (FStar.UInt.pow2_n @x0 @x1)) @x5))
             ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(252,17-252,83)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 (FStar.BitVector.bv_t @x0))
                 ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(252,17-252,83)
                 (= @x6 (FStar.UInt.to_vec @x0 (FStar.UInt.pow2_n @x0 @x1)))
                 ;; def=FStar.Seq.Base.fsti(32,23-32,24); use=FStar.UInt.fsti(252,17-252,83)
                 (= (FStar.UInt.to_vec @x0 (FStar.UInt.pow2_n @x0 @x1)) @x6))
                ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(252,17-252,83)
                (and
                 (implies
                  ;; def=FStar.UInt.fsti(250,55-250,60); use=FStar.UInt.fsti(252,46-252,47)
                  (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x0))
                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fsti(252,46-252,47)
                  (or
                   label_2
                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fsti(252,46-252,47)
                   (<
                    (BoxInt_proj_0 @x2)
                    (BoxInt_proj_0
                     (FStar.Seq.Base.length
                      U_zero
                      Prims.bool
                      (FStar.UInt.to_vec @x0 (FStar.UInt.pow2_n @x0 @x1)))))))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(252,17-252,83)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
                     ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.UInt.fsti(252,17-252,83)
                     (= @x2 @x7))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(252,17-252,83)
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType @x8 Prims.bool)
                        ;; def=FStar.UInt.fsti(252,17-252,83); use=FStar.UInt.fsti(252,17-252,83)
                        (=
                         (FStar.Seq.Base.index
                          U_zero
                          Prims.bool
                          (FStar.UInt.to_vec @x0 (FStar.UInt.pow2_n @x0 @x1))
                          @x2)
                         @x8))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(252,17-252,83)
                       (and
                        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(252,69-252,80)
                        (or
                         label_3
                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(252,69-252,80)
                         (>=
                          (BoxInt_proj_0
                           (Prims.op_Subtraction (Prims.op_Subtraction @x0 @x1) (BoxInt 1)))
                          (BoxInt_proj_0 (BoxInt 0))))
                        ;; def=FStar.BitVector.fsti(39,31-39,36); use=FStar.UInt.fsti(252,69-252,80)
                        (or
                         label_4
                         ;; def=FStar.BitVector.fsti(39,31-39,36); use=FStar.UInt.fsti(252,69-252,80)
                         (<
                          (BoxInt_proj_0
                           (Prims.op_Subtraction (Prims.op_Subtraction @x0 @x1) (BoxInt 1)))
                          (BoxInt_proj_0 @x0)))
                        ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(252,17-252,83)
                        (forall ((@x9 Term))
                         (! (implies
                           (and
                            (HasType @x9 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
                            ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(252,17-252,83)
                            (= @x9 (Prims.op_Subtraction (Prims.op_Subtraction @x0 @x1) (BoxInt 1))))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(252,17-252,83)
                           (forall ((@x10 Term))
                            (! (implies
                              (and
                               (HasType @x10 (FStar.BitVector.bv_t @x0))
                               ;; def=FStar.BitVector.fsti(39,45-39,53); use=FStar.UInt.fsti(252,56-252,81)
                               (=
                                (FStar.BitVector.elem_vec
                                 @x0
                                 (Prims.op_Subtraction (Prims.op_Subtraction @x0 @x1) (BoxInt 1)))
                                @x10))
                              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(252,17-252,83)
                              (forall ((@x11 Term))
                               (! (implies
                                 (and
                                  (HasType @x11 (FStar.BitVector.bv_t @x0))
                                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(252,17-252,83)
                                  (=
                                   @x11
                                   (FStar.BitVector.elem_vec
                                    @x0
                                    (Prims.op_Subtraction (Prims.op_Subtraction @x0 @x1) (BoxInt 1))))
                                  ;; def=FStar.Seq.Base.fsti(32,23-32,24); use=FStar.UInt.fsti(252,17-252,83)
                                  (=
                                   (FStar.BitVector.elem_vec
                                    @x0
                                    (Prims.op_Subtraction (Prims.op_Subtraction @x0 @x1) (BoxInt 1)))
                                   @x11)
                                  ;; def=FStar.UInt.fsti(250,55-250,60); use=FStar.UInt.fsti(252,82-252,83)
                                  (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x0)))
                                 ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fsti(252,82-252,83)
                                 (or
                                  label_5
                                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fsti(252,82-252,83)
                                  (<
                                   (BoxInt_proj_0 @x2)
                                   (BoxInt_proj_0
                                    (FStar.Seq.Base.length
                                     U_zero
                                     Prims.bool
                                     (FStar.BitVector.elem_vec
                                      @x0
                                      (Prims.op_Subtraction
                                       (Prims.op_Subtraction @x0 @x1)
                                       (BoxInt 1))))))))
                                :qid @query.8)))
                             :qid @query.7)))
                          :qid @query.6))))
                      :qid @query.5)))
                   :qid @query.4))))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))))
     :qid @query)))
  :named @query))
(set-option :rlimit 20000000)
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

; QUERY ID: (FStar.UInt.pow2_to_vec_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.one (Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.UInt.one
;;; Fact-ids: Name FStar.UInt.one; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(62,4-62,7); use=FStar.UInt.fsti(62,4-62,7)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.one @x0) (BoxInt 1))
    :pattern ((FStar.UInt.one @x0))
    :qid equation_FStar.UInt.one))
  :named equation_FStar.UInt.one))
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
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; Lemma: FStar.UInt.one_to_vec_lemma
;;; Fact-ids: Name FStar.UInt.one_to_vec_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.UInt.fsti(247,17-247,73); use=FStar.UInt.fst(132,4-132,20)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 (FStar.UInt.one @x0))
       @x1)
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.elem_vec @x0 (Prims.op_Subtraction @x0 (BoxInt 1)))
       @x1)))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 (FStar.UInt.one @x0))
       @x1))
    :qid lemma_FStar.UInt.one_to_vec_lemma))
  :named lemma_FStar.UInt.one_to_vec_lemma))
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
;;; Fact-ids: Name FStar.UInt.one; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(62,4-62,7); use=FStar.UInt.fsti(62,4-62,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.pos) (HasType (FStar.UInt.one @x0) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.one @x0))
    :qid typing_FStar.UInt.one))
  :named typing_FStar.UInt.one))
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
; n : Prims.pos (Prims.pos)
(declare-fun x_f26957a7e62b271a8736230b1e9c83c1_0 () Term)
; binder_x_f26957a7e62b271a8736230b1e9c83c1_0
;;; Fact-ids: 
(assert
 (! (HasType x_f26957a7e62b271a8736230b1e9c83c1_0 Prims.pos)
  :named binder_x_f26957a7e62b271a8736230b1e9c83c1_0))
; p : p: Prims.nat{p < n} (p: Prims.nat{p < n})
(declare-fun x_a6ca6afaf28feca12f50f23fc064a6db_1 () Term)
(declare-fun Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(250,33-250,45); use=FStar.UInt.fst(137,8-137,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt.fsti(250,39-250,44); use=FStar.UInt.fst(137,8-137,25)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 x_f26957a7e62b271a8736230b1e9c83c1_0))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c))
    :qid refinement_interpretation_Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c))
  :named refinement_interpretation_Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c))
; haseq for Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_f61c88f7b091b2f36e8249b0c1c7337c))
; binder_x_a6ca6afaf28feca12f50f23fc064a6db_1
;;; Fact-ids: 
(assert
 (! (HasType x_a6ca6afaf28feca12f50f23fc064a6db_1 Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c)
  :named binder_x_a6ca6afaf28feca12f50f23fc064a6db_1))
; i : i: Prims.nat{i < n} (i: Prims.nat{i < n})
(declare-fun x_a6ca6afaf28feca12f50f23fc064a6db_2 () Term)

; binder_x_a6ca6afaf28feca12f50f23fc064a6db_2
;;; Fact-ids: 
(assert
 (! (HasType x_a6ca6afaf28feca12f50f23fc064a6db_2 Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c)
  :named binder_x_a6ca6afaf28feca12f50f23fc064a6db_2))
; Uninterpreted function symbol for impure function
(declare-fun FStar.UInt.pow2_to_vec_lemma (Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.UInt.pow2_to_vec_lemma@tok () Term)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_a9dfaf12ce194acad6f367bf15840c85 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_a9dfaf12ce194acad6f367bf15840c85 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_a9dfaf12ce194acad6f367bf15840c85))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(250,33-250,45); use=FStar.UInt.fst(140,7-140,24)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_a9dfaf12ce194acad6f367bf15840c85)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt.fsti(250,39-250,44); use=FStar.UInt.fst(140,7-140,24)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0 (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_a9dfaf12ce194acad6f367bf15840c85))
    :qid refinement_interpretation_Tm_refine_a9dfaf12ce194acad6f367bf15840c85))
  :named refinement_interpretation_Tm_refine_a9dfaf12ce194acad6f367bf15840c85))
; haseq for Tm_refine_a9dfaf12ce194acad6f367bf15840c85
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_a9dfaf12ce194acad6f367bf15840c85))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_a9dfaf12ce194acad6f367bf15840c85))

; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       FStar.Seq.Base.index (FStar.UInt.to_vec (FStar.UInt.pow2_n p)) i =
;       FStar.Seq.Base.index (FStar.BitVector.elem_vec (n - p - 1)) i ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (i = n - 1 == true ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(i = n - 1 = true) ==>
;         (forall (b: Prims.bool).
;             i = n - 1 == b ==>
;             (forall (k: Prims.pure_post Prims.unit).
;                 (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} k x ==> k x) ==>
;                 (p = 0 == true ==>
;                   (forall (pure_result: Prims.unit).
;                       FStar.Seq.Base.index (FStar.UInt.to_vec (FStar.UInt.one n)) i =
;                       FStar.Seq.Base.index (FStar.BitVector.elem_vec (n - 1)) i ==>
;                       k pure_result)) /\
;                 (~(p = 0 = true) ==>
;                   (forall (b: Prims.bool).
;                       p = 0 == b ==>
;                       n - 1 > 0 /\
;                       (forall (return_val: Prims.pos).
;                           return_val == n - 1 ==>
;                           p - 1 >= 0 /\ p - 1 < n - 1 /\
;                           (forall (return_val: p: Prims.nat{p < n - 1}).
;                               return_val == p - 1 ==>
;                               (i < n ==>
;                                 i < n - 1 /\
;                                 (n - 1 << n \/ n - 1 === n /\ (p - 1 << p \/ p - 1 === p /\ i << i))
;                               ) /\
;                               (forall (any_result: i: Prims.nat{i < n}).
;                                   i == any_result ==>
;                                   (forall (pure_result: Prims.unit).
;                                       FStar.Seq.Base.index (FStar.UInt.to_vec (FStar.UInt.pow2_n (p -
;                                                   1)))
;                                         i =
;                                       FStar.Seq.Base.index (FStar.BitVector.elem_vec (n - 1 -
;                                               (p - 1) -
;                                               1))
;                                         i ==>
;                                       k pure_result))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec pow2_to_vec_lemma’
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
   ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(138,2-140,43)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(138,2-140,43)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.UInt.fsti(252,17-252,83); use=FStar.UInt.fst(138,2-140,43)
           (or
            label_2
            ;; def=FStar.UInt.fsti(252,17-252,83); use=FStar.UInt.fst(138,2-140,43)
            (=
             (FStar.Seq.Base.index
              U_zero
              Prims.bool
              (FStar.UInt.to_vec
               x_f26957a7e62b271a8736230b1e9c83c1_0
               (FStar.UInt.pow2_n
                x_f26957a7e62b271a8736230b1e9c83c1_0
                x_a6ca6afaf28feca12f50f23fc064a6db_1))
              x_a6ca6afaf28feca12f50f23fc064a6db_2)
             (FStar.Seq.Base.index
              U_zero
              Prims.bool
              (FStar.BitVector.elem_vec
               x_f26957a7e62b271a8736230b1e9c83c1_0
               (Prims.op_Subtraction
                (Prims.op_Subtraction
                 x_f26957a7e62b271a8736230b1e9c83c1_0
                 x_a6ca6afaf28feca12f50f23fc064a6db_1)
                (BoxInt 1)))
              x_a6ca6afaf28feca12f50f23fc064a6db_2))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(138,2-140,43)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(138,2-140,43)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(138,2-140,43)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(138,2-140,43)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(138,2-140,43)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(138,2-140,43)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.UInt.fst(138,2-140,43)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.UInt.fst(138,2-140,43)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(138,2-140,43)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(138,2-140,43)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fst(138,2-140,43)
         (and
          (implies
           ;; def=FStar.UInt.fst(138,5-138,14); use=FStar.UInt.fst(138,5-138,14)
           (=
            (Prims.op_Equality
             Prims.int
             x_a6ca6afaf28feca12f50f23fc064a6db_2
             (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
            (BoxBool true))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(138,2-140,43)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(138,2-140,43)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(138,2-140,43)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fst(138,2-140,43)
           (not
            ;; def=FStar.UInt.fst(138,5-138,14); use=FStar.UInt.fst(138,5-138,14)
            (=
             (Prims.op_Equality
              Prims.int
              x_a6ca6afaf28feca12f50f23fc064a6db_2
              (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
             (BoxBool true)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.UInt.fst(138,2-140,43)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.bool)
               ;; def=FStar.UInt.fst(138,5-140,43); use=FStar.UInt.fst(138,5-140,43)
               (=
                (Prims.op_Equality
                 Prims.int
                 x_a6ca6afaf28feca12f50f23fc064a6db_2
                 (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
                @x2))
              ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(138,2-140,43)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.pure_post U_zero Prims.unit))
                  ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(138,2-140,43)
                  (forall ((@x4 Term))
                   (! (implies
                     ;; def=Prims.fst(368,75-368,81); use=FStar.UInt.fst(138,2-140,43)
                     (Valid
                      ;; def=Prims.fst(368,75-368,81); use=FStar.UInt.fst(138,2-140,43)
                      (ApplyTT @x1 @x4))
                     ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(138,2-140,43)
                     (Valid
                      ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(138,2-140,43)
                      (ApplyTT @x3 @x4)))
                    :weight 0
                    :pattern ((ApplyTT @x3 @x4))
                    :qid @query.7)))
                 ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fst(138,2-140,43)
                 (and
                  (implies
                   ;; def=FStar.UInt.fst(139,10-139,15); use=FStar.UInt.fst(139,10-139,15)
                   (=
                    (Prims.op_Equality Prims.int x_a6ca6afaf28feca12f50f23fc064a6db_1 (BoxInt 0))
                    (BoxBool true))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(139,21-139,37)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Prims.unit)
                       ;; def=FStar.UInt.fsti(247,17-247,73); use=FStar.UInt.fst(139,21-139,37)
                       (=
                        (FStar.Seq.Base.index
                         U_zero
                         Prims.bool
                         (FStar.UInt.to_vec
                          x_f26957a7e62b271a8736230b1e9c83c1_0
                          (FStar.UInt.one x_f26957a7e62b271a8736230b1e9c83c1_0))
                         x_a6ca6afaf28feca12f50f23fc064a6db_2)
                        (FStar.Seq.Base.index
                         U_zero
                         Prims.bool
                         (FStar.BitVector.elem_vec
                          x_f26957a7e62b271a8736230b1e9c83c1_0
                          (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
                         x_a6ca6afaf28feca12f50f23fc064a6db_2)))
                      ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(139,21-139,37)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(139,21-139,37)
                       (ApplyTT @x3 @x4)))
                     :qid @query.8)))
                  (implies
                   ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fst(138,2-140,43)
                   (not
                    ;; def=FStar.UInt.fst(139,10-139,15); use=FStar.UInt.fst(139,10-139,15)
                    (=
                     (Prims.op_Equality Prims.int x_a6ca6afaf28feca12f50f23fc064a6db_1 (BoxInt 0))
                     (BoxBool true)))
                   ;; def=Prims.fst(381,28-381,49); use=FStar.UInt.fst(138,2-140,43)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Prims.bool)
                       ;; def=FStar.UInt.fst(139,10-140,43); use=FStar.UInt.fst(139,10-140,43)
                       (=
                        (Prims.op_Equality Prims.int x_a6ca6afaf28feca12f50f23fc064a6db_1 (BoxInt 0))
                        @x4))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(138,2-140,43)
                      (and
                       ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(140,26-140,33)
                       (or
                        label_3
                        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(140,26-140,33)
                        (>
                         (BoxInt_proj_0
                          (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
                         (BoxInt_proj_0 (BoxInt 0))))
                       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(138,2-140,43)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 Prims.pos)
                           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(138,2-140,43)
                           (=
                            @x5
                            (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))))
                          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(138,2-140,43)
                          (and
                           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(140,34-140,41)
                           (or
                            label_4
                            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(140,34-140,41)
                            (>=
                             (BoxInt_proj_0
                              (Prims.op_Subtraction x_a6ca6afaf28feca12f50f23fc064a6db_1 (BoxInt 1)))
                             (BoxInt_proj_0 (BoxInt 0))))
                           ;; def=FStar.UInt.fsti(250,39-250,44); use=FStar.UInt.fst(140,34-140,41)
                           (or
                            label_5
                            ;; def=FStar.UInt.fsti(250,39-250,44); use=FStar.UInt.fst(140,34-140,41)
                            (<
                             (BoxInt_proj_0
                              (Prims.op_Subtraction x_a6ca6afaf28feca12f50f23fc064a6db_1 (BoxInt 1)))
                             (BoxInt_proj_0
                              (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))))
                           ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(138,2-140,43)
                           (forall ((@x6 Term))
                            (! (implies
                              (and
                               (HasType @x6 Tm_refine_a9dfaf12ce194acad6f367bf15840c85)
                               ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(138,2-140,43)
                               (=
                                @x6
                                (Prims.op_Subtraction
                                 x_a6ca6afaf28feca12f50f23fc064a6db_1
                                 (BoxInt 1))))
                              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(138,2-140,43)
                              (and
                               (implies
                                ;; def=FStar.UInt.fsti(250,55-250,60); use=FStar.UInt.fst(140,42-140,43)
                                (<
                                 (BoxInt_proj_0 x_a6ca6afaf28feca12f50f23fc064a6db_2)
                                 (BoxInt_proj_0 x_f26957a7e62b271a8736230b1e9c83c1_0))
                                ;; def=FStar.UInt.fst(137,27-140,43); use=FStar.UInt.fst(140,42-140,43)
                                (and
                                 ;; def=FStar.UInt.fsti(250,55-250,60); use=FStar.UInt.fst(140,42-140,43)
                                 (or
                                  label_6
                                  ;; def=FStar.UInt.fsti(250,55-250,60); use=FStar.UInt.fst(140,42-140,43)
                                  (<
                                   (BoxInt_proj_0 x_a6ca6afaf28feca12f50f23fc064a6db_2)
                                   (BoxInt_proj_0
                                    (Prims.op_Subtraction
                                     x_f26957a7e62b271a8736230b1e9c83c1_0
                                     (BoxInt 1)))))
                                 ;; def=FStar.UInt.fst(137,27-140,43); use=FStar.UInt.fst(140,42-140,43)
                                 (or
                                  label_7
                                  ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(140,42-140,43)
                                  (Valid
                                   ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(140,42-140,43)
                                   (Prims.precedes
                                    U_zero
                                    U_zero
                                    Prims.pos
                                    Prims.pos
                                    (Prims.op_Subtraction
                                     x_f26957a7e62b271a8736230b1e9c83c1_0
                                     (BoxInt 1))
                                    x_f26957a7e62b271a8736230b1e9c83c1_0))
                                  ;; def=FStar.UInt.fst(137,27-140,43); use=FStar.UInt.fst(140,42-140,43)
                                  (and
                                   ;; def=FStar.UInt.fst(137,27-137,28); use=FStar.UInt.fst(140,42-140,43)
                                   (Valid
                                    ;; def=FStar.UInt.fst(137,27-137,28); use=FStar.UInt.fst(140,42-140,43)
                                    (Prims.op_Equals_Equals_Equals
                                     U_zero
                                     Prims.pos
                                     Prims.pos
                                     (Prims.op_Subtraction
                                      x_f26957a7e62b271a8736230b1e9c83c1_0
                                      (BoxInt 1))
                                     x_f26957a7e62b271a8736230b1e9c83c1_0))
                                   ;; def=FStar.UInt.fst(137,29-140,43); use=FStar.UInt.fst(140,42-140,43)
                                   (or
                                    ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(140,42-140,43)
                                    (Valid
                                     ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(140,42-140,43)
                                     (Prims.precedes
                                      U_zero
                                      U_zero
                                      Prims.nat
                                      Prims.nat
                                      (Prims.op_Subtraction
                                       x_a6ca6afaf28feca12f50f23fc064a6db_1
                                       (BoxInt 1))
                                      x_a6ca6afaf28feca12f50f23fc064a6db_1))
                                    ;; def=FStar.UInt.fst(137,29-140,43); use=FStar.UInt.fst(140,42-140,43)
                                    (and
                                     ;; def=FStar.UInt.fst(137,29-137,30); use=FStar.UInt.fst(140,42-140,43)
                                     (Valid
                                      ;; def=FStar.UInt.fst(137,29-137,30); use=FStar.UInt.fst(140,42-140,43)
                                      (Prims.op_Equals_Equals_Equals
                                       U_zero
                                       Prims.nat
                                       Prims.nat
                                       (Prims.op_Subtraction
                                        x_a6ca6afaf28feca12f50f23fc064a6db_1
                                        (BoxInt 1))
                                       x_a6ca6afaf28feca12f50f23fc064a6db_1))
                                     ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(140,42-140,43)
                                     (Valid
                                      ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(140,42-140,43)
                                      (Prims.precedes
                                       U_zero
                                       U_zero
                                       Prims.nat
                                       Prims.nat
                                       x_a6ca6afaf28feca12f50f23fc064a6db_2
                                       x_a6ca6afaf28feca12f50f23fc064a6db_2))))))))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(138,2-140,43)
                               (forall ((@x7 Term))
                                (! (implies
                                  (and
                                   (HasType @x7 Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c)
                                   ;; def=FStar.UInt.fsti(250,49-250,50); use=FStar.UInt.fst(138,2-140,43)
                                   (= x_a6ca6afaf28feca12f50f23fc064a6db_2 @x7))
                                  ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(140,7-140,24)
                                  (forall ((@x8 Term))
                                   (! (implies
                                     (and
                                      (HasType @x8 Prims.unit)
                                      ;; def=FStar.UInt.fsti(252,17-252,83); use=FStar.UInt.fst(140,7-140,24)
                                      (=
                                       (FStar.Seq.Base.index
                                        U_zero
                                        Prims.bool
                                        (FStar.UInt.to_vec
                                         (Prims.op_Subtraction
                                          x_f26957a7e62b271a8736230b1e9c83c1_0
                                          (BoxInt 1))
                                         (FStar.UInt.pow2_n
                                          (Prims.op_Subtraction
                                           x_f26957a7e62b271a8736230b1e9c83c1_0
                                           (BoxInt 1))
                                          (Prims.op_Subtraction
                                           x_a6ca6afaf28feca12f50f23fc064a6db_1
                                           (BoxInt 1))))
                                        x_a6ca6afaf28feca12f50f23fc064a6db_2)
                                       (FStar.Seq.Base.index
                                        U_zero
                                        Prims.bool
                                        (FStar.BitVector.elem_vec
                                         (Prims.op_Subtraction
                                          x_f26957a7e62b271a8736230b1e9c83c1_0
                                          (BoxInt 1))
                                         (Prims.op_Subtraction
                                          (Prims.op_Subtraction
                                           (Prims.op_Subtraction
                                            x_f26957a7e62b271a8736230b1e9c83c1_0
                                            (BoxInt 1))
                                           (Prims.op_Subtraction
                                            x_a6ca6afaf28feca12f50f23fc064a6db_1
                                            (BoxInt 1)))
                                          (BoxInt 1)))
                                        x_a6ca6afaf28feca12f50f23fc064a6db_2)))
                                     ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(140,7-140,24)
                                     (Valid
                                      ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(140,7-140,24)
                                      (ApplyTT @x3 @x8)))
                                    :qid @query.13)))
                                 :qid @query.12))))
                             :qid @query.11))))
                         :qid @query.10))))
                     :qid @query.9)))))
                :qid @query.6)))
             :qid @query.5)))))
        :qid @query.2)))
     :qid @query)))
  :named @query))
(set-option :rlimit 20000000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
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

; QUERY ID: (FStar.UInt.pow2_to_vec_lemma, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



(declare-fun Tm_refine_44fbcd56f0b87152af6f364eadec0113 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(137,27-140,43); use=FStar.UInt.fst(137,27-140,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_44fbcd56f0b87152af6f364eadec0113 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_44fbcd56f0b87152af6f364eadec0113 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_44fbcd56f0b87152af6f364eadec0113))
  :named refinement_kinding_Tm_refine_44fbcd56f0b87152af6f364eadec0113))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(137,27-140,43); use=FStar.UInt.fst(137,27-140,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_44fbcd56f0b87152af6f364eadec0113 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt.fsti(250,55-250,60); use=FStar.UInt.fst(137,8-137,25)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))
      ;; def=FStar.UInt.fst(137,27-140,43); use=FStar.UInt.fst(137,27-140,43)
      ;; def=FStar.UInt.fst(137,27-140,43); use=FStar.UInt.fst(137,27-140,43)
      (or
       ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(138,2-140,43)
       (Valid
        ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(138,2-140,43)
        (Prims.precedes U_zero U_zero Prims.pos Prims.pos @x2 @x3))
       ;; def=FStar.UInt.fst(137,27-140,43); use=FStar.UInt.fst(137,27-140,43)
       (and
        ;; def=FStar.UInt.fst(137,27-137,28); use=FStar.UInt.fst(137,27-137,28)
        (Valid
         ;; def=FStar.UInt.fst(137,27-137,28); use=FStar.UInt.fst(137,27-137,28)
         (Prims.op_Equals_Equals_Equals U_zero Prims.pos Prims.pos @x2 @x3))
        ;; def=FStar.UInt.fst(137,29-140,43); use=FStar.UInt.fst(137,29-140,43)
        (or
         ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(138,2-140,43)
         (Valid
          ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(138,2-140,43)
          (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x4 @x5))
         ;; def=FStar.UInt.fst(137,29-140,43); use=FStar.UInt.fst(137,29-140,43)
         (and
          ;; def=FStar.UInt.fst(137,29-137,30); use=FStar.UInt.fst(137,29-137,30)
          (Valid
           ;; def=FStar.UInt.fst(137,29-137,30); use=FStar.UInt.fst(137,29-137,30)
           (Prims.op_Equals_Equals_Equals U_zero Prims.nat Prims.nat @x4 @x5))
          ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(138,2-140,43)
          (Valid
           ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(138,2-140,43)
           (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 @x6))))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_44fbcd56f0b87152af6f364eadec0113 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_44fbcd56f0b87152af6f364eadec0113))
  :named refinement_interpretation_Tm_refine_44fbcd56f0b87152af6f364eadec0113))
; haseq for Tm_refine_44fbcd56f0b87152af6f364eadec0113
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(137,27-140,43); use=FStar.UInt.fst(137,27-140,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_44fbcd56f0b87152af6f364eadec0113 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_44fbcd56f0b87152af6f364eadec0113 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_44fbcd56f0b87152af6f364eadec0113))
  :named haseqTm_refine_44fbcd56f0b87152af6f364eadec0113))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(251,18-251,22); use=FStar.UInt.fst(137,8-137,25)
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


; Encoding query formula : forall (n: Prims.pos)
;   (p: Prims.nat{p < n})
;   (i: Prims.nat{i < n})
;   (n: Prims.pos)
;   (p: Prims.nat{p < n})
;   (i: (i: Prims.nat{i < n}){n << n \/ n === n /\ (p << p \/ p === p /\ i << i)})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (n > 0 ==> n >= 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (forall (any_result: FStar.BitVector.bv_t n).
;           FStar.UInt.to_vec (FStar.UInt.pow2_n p) == any_result ==>
;           (forall (return_val: FStar.BitVector.bv_t n).
;               return_val == FStar.UInt.to_vec (FStar.UInt.pow2_n p) ==>
;               FStar.UInt.to_vec (FStar.UInt.pow2_n p) == return_val ==>
;               (i < n /\ (n << n \/ n === n /\ (p << p \/ p === p /\ i << i)) ==>
;                 i < FStar.Seq.Base.length (FStar.UInt.to_vec (FStar.UInt.pow2_n p))) /\
;               (forall (any_result:
;                   i: (i: Prims.nat{i < n}){n << n \/ n === n /\ (p << p \/ p === p /\ i << i)}).
;                   i == any_result ==>
;                   (forall (any_result: Prims.bool).
;                       FStar.Seq.Base.index (FStar.UInt.to_vec (FStar.UInt.pow2_n p)) i == any_result ==>
;                       n - p - 1 >= 0 /\ n - p - 1 < n /\
;                       (forall (return_val: i: Prims.nat{i < n}).
;                           return_val == n - p - 1 ==>
;                           (forall (any_result: FStar.BitVector.bv_t n).
;                               FStar.BitVector.elem_vec (n - p - 1) == any_result ==>
;                               (forall (return_val: FStar.BitVector.bv_t n).
;                                   return_val == FStar.BitVector.elem_vec (n - p - 1) ==>
;                                   FStar.BitVector.elem_vec (n - p - 1) == return_val ==>
;                                   i < n /\ (n << n \/ n === n /\ (p << p \/ p === p /\ i << i)) ==>
;                                   i < FStar.Seq.Base.length (FStar.BitVector.elem_vec (n - p - 1))))
;                       ))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec pow2_to_vec_lemma’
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
   ;; def=FStar.UInt.fst(137,0-140,43); use=FStar.UInt.fst(137,0-140,43)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 Prims.pos)
       (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
       (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
       (HasType @x3 Prims.pos)
       (HasType @x4 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x3))
       (HasType @x5 (Tm_refine_44fbcd56f0b87152af6f364eadec0113 @x3 @x0 @x4 @x1 @x2))
       (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(137,8-137,25)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(137,8-137,25)
        (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(252,40-252,41)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(137,8-137,25)
         (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(137,8-137,25)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.pos)
           ;; def=FStar.UInt.fsti(181,17-250,25); use=FStar.UInt.fst(137,8-137,25)
           (= @x3 @x7))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(137,8-137,25)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 (FStar.BitVector.bv_t @x3))
              ;; def=FStar.UInt.fsti(181,45-252,45); use=FStar.UInt.fst(137,8-137,25)
              (= (FStar.UInt.to_vec @x3 (FStar.UInt.pow2_n @x3 @x4)) @x8))
             ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(137,8-137,25)
             (forall ((@x9 Term))
              (! (implies
                (and
                 (HasType @x9 (FStar.BitVector.bv_t @x3))
                 ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(137,8-137,25)
                 (= @x9 (FStar.UInt.to_vec @x3 (FStar.UInt.pow2_n @x3 @x4)))
                 ;; def=FStar.Seq.Base.fsti(32,23-32,24); use=FStar.UInt.fst(137,8-137,25)
                 (= (FStar.UInt.to_vec @x3 (FStar.UInt.pow2_n @x3 @x4)) @x9))
                ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(137,8-137,25)
                (and
                 (implies
                  ;; def=FStar.UInt.fst(137,27-140,43); use=FStar.UInt.fst(137,8-137,25)
                  (and
                   ;; def=FStar.UInt.fsti(250,55-250,60); use=FStar.UInt.fst(137,8-137,25)
                   (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 @x3))
                   ;; def=FStar.UInt.fst(137,27-140,43); use=FStar.UInt.fst(137,8-137,25)
                   ;; def=FStar.UInt.fst(137,27-140,43); use=FStar.UInt.fst(137,8-137,25)
                   (or
                    ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(137,8-137,25)
                    (Valid
                     ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(137,8-137,25)
                     (Prims.precedes U_zero U_zero Prims.pos Prims.pos @x3 @x0))
                    ;; def=FStar.UInt.fst(137,27-140,43); use=FStar.UInt.fst(137,8-137,25)
                    (and
                     ;; def=FStar.UInt.fst(137,27-137,28); use=FStar.UInt.fst(137,8-137,25)
                     (Valid
                      ;; def=FStar.UInt.fst(137,27-137,28); use=FStar.UInt.fst(137,8-137,25)
                      (Prims.op_Equals_Equals_Equals U_zero Prims.pos Prims.pos @x3 @x0))
                     ;; def=FStar.UInt.fst(137,29-140,43); use=FStar.UInt.fst(137,8-137,25)
                     (or
                      ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(137,8-137,25)
                      (Valid
                       ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(137,8-137,25)
                       (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x4 @x1))
                      ;; def=FStar.UInt.fst(137,29-140,43); use=FStar.UInt.fst(137,8-137,25)
                      (and
                       ;; def=FStar.UInt.fst(137,29-137,30); use=FStar.UInt.fst(137,8-137,25)
                       (Valid
                        ;; def=FStar.UInt.fst(137,29-137,30); use=FStar.UInt.fst(137,8-137,25)
                        (Prims.op_Equals_Equals_Equals U_zero Prims.nat Prims.nat @x4 @x1))
                       ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(137,8-137,25)
                       (Valid
                        ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(137,8-137,25)
                        (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x5 @x2)))))))
                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fsti(252,46-252,47)
                  (or
                   label_2
                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(137,8-137,25)
                   (<
                    (BoxInt_proj_0 @x5)
                    (BoxInt_proj_0
                     (FStar.Seq.Base.length
                      U_zero
                      Prims.bool
                      (FStar.UInt.to_vec @x3 (FStar.UInt.pow2_n @x3 @x4)))))))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(137,8-137,25)
                 (forall ((@x10 Term))
                  (! (implies
                    (and
                     (HasType @x10 (Tm_refine_44fbcd56f0b87152af6f364eadec0113 @x3 @x0 @x4 @x1 @x2))
                     ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.UInt.fst(137,8-137,25)
                     (= @x5 @x10))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(137,8-137,25)
                    (forall ((@x11 Term))
                     (! (implies
                       (and
                        (HasType @x11 Prims.bool)
                        ;; def=FStar.UInt.fst(137,8-137,25); use=FStar.UInt.fst(137,8-137,25)
                        (=
                         (FStar.Seq.Base.index
                          U_zero
                          Prims.bool
                          (FStar.UInt.to_vec @x3 (FStar.UInt.pow2_n @x3 @x4))
                          @x5)
                         @x11))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(137,8-137,25)
                       (and
                        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(137,8-137,25)
                        (or
                         label_3
                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(137,8-137,25)
                         (>=
                          (BoxInt_proj_0
                           (Prims.op_Subtraction (Prims.op_Subtraction @x3 @x4) (BoxInt 1)))
                          (BoxInt_proj_0 (BoxInt 0))))
                        ;; def=FStar.BitVector.fsti(39,31-39,36); use=FStar.UInt.fst(137,8-137,25)
                        (or
                         label_4
                         ;; def=FStar.BitVector.fsti(39,31-39,36); use=FStar.UInt.fst(137,8-137,25)
                         (<
                          (BoxInt_proj_0
                           (Prims.op_Subtraction (Prims.op_Subtraction @x3 @x4) (BoxInt 1)))
                          (BoxInt_proj_0 @x3)))
                        ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(137,8-137,25)
                        (forall ((@x12 Term))
                         (! (implies
                           (and
                            (HasType @x12 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x3))
                            ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(137,8-137,25)
                            (= @x12 (Prims.op_Subtraction (Prims.op_Subtraction @x3 @x4) (BoxInt 1))))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(137,8-137,25)
                           (forall ((@x13 Term))
                            (! (implies
                              (and
                               (HasType @x13 (FStar.BitVector.bv_t @x3))
                               ;; def=FStar.BitVector.fsti(39,45-39,53); use=FStar.UInt.fst(137,8-137,25)
                               (=
                                (FStar.BitVector.elem_vec
                                 @x3
                                 (Prims.op_Subtraction (Prims.op_Subtraction @x3 @x4) (BoxInt 1)))
                                @x13))
                              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(137,8-137,25)
                              (forall ((@x14 Term))
                               (! (implies
                                 (and
                                  (HasType @x14 (FStar.BitVector.bv_t @x3))
                                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(137,8-137,25)
                                  (=
                                   @x14
                                   (FStar.BitVector.elem_vec
                                    @x3
                                    (Prims.op_Subtraction (Prims.op_Subtraction @x3 @x4) (BoxInt 1))))
                                  ;; def=FStar.Seq.Base.fsti(32,23-32,24); use=FStar.UInt.fst(137,8-137,25)
                                  (=
                                   (FStar.BitVector.elem_vec
                                    @x3
                                    (Prims.op_Subtraction (Prims.op_Subtraction @x3 @x4) (BoxInt 1)))
                                   @x14)
                                  ;; def=FStar.UInt.fsti(250,55-250,60); use=FStar.UInt.fst(137,8-137,25)
                                  (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 @x3))
                                  ;; def=FStar.UInt.fst(137,27-140,43); use=FStar.UInt.fst(137,8-137,25)
                                  ;; def=FStar.UInt.fst(137,27-140,43); use=FStar.UInt.fst(137,8-137,25)
                                  (or
                                   ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(137,8-137,25)
                                   (Valid
                                    ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(137,8-137,25)
                                    (Prims.precedes U_zero U_zero Prims.pos Prims.pos @x3 @x0))
                                   ;; def=FStar.UInt.fst(137,27-140,43); use=FStar.UInt.fst(137,8-137,25)
                                   (and
                                    ;; def=FStar.UInt.fst(137,27-137,28); use=FStar.UInt.fst(137,8-137,25)
                                    (Valid
                                     ;; def=FStar.UInt.fst(137,27-137,28); use=FStar.UInt.fst(137,8-137,25)
                                     (Prims.op_Equals_Equals_Equals
                                      U_zero
                                      Prims.pos
                                      Prims.pos
                                      @x3
                                      @x0))
                                    ;; def=FStar.UInt.fst(137,29-140,43); use=FStar.UInt.fst(137,8-137,25)
                                    (or
                                     ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(137,8-137,25)
                                     (Valid
                                      ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(137,8-137,25)
                                      (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x4 @x1))
                                     ;; def=FStar.UInt.fst(137,29-140,43); use=FStar.UInt.fst(137,8-137,25)
                                     (and
                                      ;; def=FStar.UInt.fst(137,29-137,30); use=FStar.UInt.fst(137,8-137,25)
                                      (Valid
                                       ;; def=FStar.UInt.fst(137,29-137,30); use=FStar.UInt.fst(137,8-137,25)
                                       (Prims.op_Equals_Equals_Equals
                                        U_zero
                                        Prims.nat
                                        Prims.nat
                                        @x4
                                        @x1))
                                      ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(137,8-137,25)
                                      (Valid
                                       ;; def=FStar.UInt.fst(138,2-140,43); use=FStar.UInt.fst(137,8-137,25)
                                       (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x5 @x2)))))))
                                 ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fsti(252,82-252,83)
                                 (or
                                  label_5
                                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(137,8-137,25)
                                  (<
                                   (BoxInt_proj_0 @x5)
                                   (BoxInt_proj_0
                                    (FStar.Seq.Base.length
                                     U_zero
                                     Prims.bool
                                     (FStar.BitVector.elem_vec
                                      @x3
                                      (Prims.op_Subtraction
                                       (Prims.op_Subtraction @x3 @x4)
                                       (BoxInt 1))))))))
                                :qid @query.8)))
                             :qid @query.7)))
                          :qid @query.6))))
                      :qid @query.5)))
                   :qid @query.4))))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))))
     :qid @query)))
  :named @query))
(set-option :rlimit 20000000)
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

; QUERY ID: (FStar.UInt.pow2_to_vec_lemma, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.UInt.from_vec (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.UInt.from_vec.fuel_instrumented (Fuel Term Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.UInt.from_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt.from_vec @x0 @x1) (FStar.UInt.from_vec.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.UInt.from_vec @x0 @x1))
    :qid @fuel_correspondence_FStar.UInt.from_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.UInt.from_vec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.UInt.from_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.from_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
     (FStar.UInt.from_vec.fuel_instrumented ZFuel @x1 @x2))
    :pattern ((FStar.UInt.from_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid @fuel_irrelevance_FStar.UInt.from_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.UInt.from_vec.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.UInt.from_vec
;;; Fact-ids: Name FStar.UInt.from_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.nat) (HasType @x2 (FStar.BitVector.bv_t @x1)))
     (=
      (FStar.UInt.from_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
      (let ((@lb3 (Prims.op_Equality Prims.int @x1 (BoxInt 0))))
       (ite
        (= @lb3 (BoxBool true))
        (BoxInt 0)
        (Prims.op_Addition
         (Prims.op_Star
          (BoxInt 2)
          (FStar.UInt.from_vec.fuel_instrumented
           @u0
           (Prims.op_Subtraction @x1 (BoxInt 1))
           (FStar.Seq.Base.slice
            U_zero
            Prims.bool
            @x2
            (BoxInt 0)
            (Prims.op_Subtraction @x1 (BoxInt 1)))))
         (let
           ((@lb4 (FStar.Seq.Base.index U_zero Prims.bool @x2 (Prims.op_Subtraction @x1 (BoxInt 1)))))
          (ite (= @lb4 (BoxBool true)) (BoxInt 1) (BoxInt 0))))))))
    :weight 0
    :pattern ((FStar.UInt.from_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid equation_with_fuel_FStar.UInt.from_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.UInt.from_vec.fuel_instrumented))
; haseq for Tm_refine_1628fa8159c35bdaa68f121a383a6a00
;;; Fact-ids: Name FStar.Seq.Properties.seq_find_aux; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(382,59-382,89); use=FStar.Seq.Properties.fsti(382,59-382,89)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2))))
    :qid haseqTm_refine_1628fa8159c35bdaa68f121a383a6a00))
  :named haseqTm_refine_1628fa8159c35bdaa68f121a383a6a00))
; haseq for Tm_refine_1ba8fd8bb363097813064c67740b2de5
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(625,2-625,40); use=FStar.Seq.Properties.fsti(625,2-625,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2))))
    :qid haseqTm_refine_1ba8fd8bb363097813064c67740b2de5))
  :named haseqTm_refine_1ba8fd8bb363097813064c67740b2de5))
; haseq for Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1))))
    :qid haseqTm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named haseqTm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; haseq for Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Seq.Base.fsti(64,43-64,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
  :named haseqTm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
; haseq for Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named haseqTm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
; Lemma: FStar.Seq.Base.lemma_index_slice
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x3 @x1 @x2))
      (HasType @x5 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x4 @x3)))
     ;; def=FStar.Seq.Base.fsti(160,11-160,53); use=FStar.Seq.Base.fsti(160,11-160,53)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5)
      (FStar.Seq.Base.index @u0 @x1 @x2 (Prims.op_Addition @x5 @x3))))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5))
    :qid lemma_FStar.Seq.Base.lemma_index_slice))
  :named lemma_FStar.Seq.Base.lemma_index_slice))
; Lemma: FStar.Seq.Base.lemma_len_slice
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_slice; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x3 @x1 @x2)))
     ;; def=FStar.Seq.Base.fsti(129,11-129,41); use=FStar.Seq.Base.fsti(129,11-129,41)
     (=
      (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4))
      (Prims.op_Subtraction @x4 @x3)))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_FStar.Seq.Base.lemma_len_slice))
  :named lemma_FStar.Seq.Base.lemma_len_slice))
; Lemma: FStar.Seq.Properties.slice_is_empty
;;; Fact-ids: Name FStar.Seq.Properties.slice_is_empty; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2)))
     ;; def=FStar.Seq.Properties.fsti(608,11-608,37); use=FStar.Seq.Properties.fsti(608,11-608,37)
     (= (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x3) (FStar.Seq.Base.empty @u0 @x1)))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x3))
    :qid lemma_FStar.Seq.Properties.slice_is_empty))
  :named lemma_FStar.Seq.Properties.slice_is_empty))
; Lemma: FStar.Seq.Properties.slice_length
;;; Fact-ids: Name FStar.Seq.Properties.slice_length; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=FStar.Seq.Properties.fsti(616,11-616,38); use=FStar.Seq.Properties.fsti(616,11-616,38)
     (= (FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 0) (FStar.Seq.Base.length @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 0) (FStar.Seq.Base.length @u0 @x1 @x2)))
    :qid lemma_FStar.Seq.Properties.slice_length))
  :named lemma_FStar.Seq.Properties.slice_length))
; Lemma: FStar.Seq.Properties.slice_slice
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x3 @x1 @x2))
      (HasType @x5 Prims.nat)
      (HasType @x6 (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x5 @x4 @x3)))
     ;; def=FStar.Seq.Properties.fsti(628,11-628,71); use=FStar.Seq.Properties.fsti(628,11-628,71)
     (=
      (FStar.Seq.Base.slice @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5 @x6)
      (FStar.Seq.Base.slice @u0 @x1 @x2 (Prims.op_Addition @x3 @x5) (Prims.op_Addition @x3 @x6))))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5 @x6))
    :qid lemma_FStar.Seq.Properties.slice_slice))
  :named lemma_FStar.Seq.Properties.slice_slice))
; Lemma: FStar.Seq.Properties.slice_upd
;;; Fact-ids: Name FStar.Seq.Properties.slice_upd; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x3 @x1 @x2))
      (HasType @x5 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
      (HasType @x6 @x1)
      ;; def=FStar.Seq.Properties.fsti(105,12-105,27); use=FStar.Seq.Properties.fsti(105,12-105,27)
      (or
       ;; def=FStar.Seq.Properties.fsti(105,12-105,17); use=FStar.Seq.Properties.fsti(105,12-105,17)
       (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 @x3))
       ;; def=FStar.Seq.Properties.fsti(105,21-105,27); use=FStar.Seq.Properties.fsti(105,21-105,27)
       (<= (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x5))))
     ;; def=FStar.Seq.Properties.fsti(106,12-106,48); use=FStar.Seq.Properties.fsti(106,12-106,48)
     (=
      (FStar.Seq.Base.slice @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x2 @x5 @x6) @x3 @x4)
      (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x2 @x5 @x6) @x3 @x4))
    :qid lemma_FStar.Seq.Properties.slice_upd))
  :named lemma_FStar.Seq.Properties.slice_upd))
; Lemma: FStar.Seq.Properties.upd_slice
;;; Fact-ids: Name FStar.Seq.Properties.upd_slice; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x3 @x1 @x2))
      (HasType @x5 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x4 @x3))
      (HasType @x6 @x1)
      ;; def=FStar.Seq.Properties.fsti(111,12-111,21); use=FStar.Seq.Properties.fsti(111,12-111,21)
      (< (BoxInt_proj_0 (Prims.op_Addition @x3 @x5)) (BoxInt_proj_0 @x4)))
     ;; def=FStar.Seq.Properties.fsti(112,12-112,64); use=FStar.Seq.Properties.fsti(112,12-112,64)
     (=
      (FStar.Seq.Base.upd @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5 @x6)
      (FStar.Seq.Base.slice
       @u0
       @x1
       (FStar.Seq.Base.upd @u0 @x1 @x2 (Prims.op_Addition @x3 @x5) @x6)
       @x3
       @x4)))
    :pattern ((FStar.Seq.Base.upd @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5 @x6))
    :qid lemma_FStar.Seq.Properties.upd_slice))
  :named lemma_FStar.Seq.Properties.upd_slice))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.seq_find_aux; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(382,59-382,89); use=FStar.Seq.Properties.fsti(382,59-382,89)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(382,68-382,87); use=FStar.Seq.Properties.fsti(382,68-382,87)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
  :named refinement_interpretation_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(625,2-625,40); use=FStar.Seq.Properties.fsti(625,2-625,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(625,12-625,20); use=FStar.Seq.Properties.fsti(625,12-625,20)
      (<= (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(625,24-625,37); use=FStar.Seq.Properties.fsti(625,24-625,37)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.op_Subtraction @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
  :named refinement_interpretation_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(158,94-158,103); use=FStar.Seq.Base.fsti(158,94-158,103)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.op_Subtraction @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named refinement_interpretation_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Seq.Base.fsti(64,43-64,73)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x3 @x1))
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x1 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
  :named refinement_interpretation_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(158,60-158,66); use=FStar.Seq.Base.fsti(158,60-158,66)
      (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Base.fsti(158,70-158,83); use=FStar.Seq.Base.fsti(158,70-158,83)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named refinement_interpretation_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.seq_find_aux; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(382,59-382,89); use=FStar.Seq.Properties.fsti(382,59-382,89)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
  :named refinement_kinding_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(625,2-625,40); use=FStar.Seq.Properties.fsti(625,2-625,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
  :named refinement_kinding_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named refinement_kinding_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Seq.Base.fsti(64,43-64,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
  :named refinement_kinding_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named refinement_kinding_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.UInt.from_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.nat) (HasType @x2 (FStar.BitVector.bv_t @x1)))
     (HasType (FStar.UInt.from_vec.fuel_instrumented @u0 @x1 @x2) (FStar.UInt.uint_t @x1)))
    :pattern ((FStar.UInt.from_vec.fuel_instrumented @u0 @x1 @x2))
    :qid token_correspondence_FStar.UInt.from_vec.fuel_instrumented))
  :named token_correspondence_FStar.UInt.from_vec.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,4-64,9); use=FStar.Seq.Base.fsti(64,4-64,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x3 @x1 @x2)))
     (HasType (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Seq.Base.slice))
  :named typing_FStar.Seq.Base.slice))
; free var typing
;;; Fact-ids: Name FStar.UInt.from_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.BitVector.bv_t @x0)))
     (HasType (FStar.UInt.from_vec @x0 @x1) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.from_vec @x0 @x1))
    :qid typing_FStar.UInt.from_vec))
  :named typing_FStar.UInt.from_vec))
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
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
 (! ;; def=FStar.UInt.fsti(256,18-256,22); use=FStar.UInt.fsti(256,2-256,7)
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
; Encoding query formula : forall (n: Prims.pos) (p: Prims.nat{p < n}) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (n > 0 ==> n >= 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (forall (any_result: Type0).
;           FStar.UInt.uint_t n == any_result ==>
;           Prims.hasEq (FStar.UInt.uint_t n) /\
;           (forall (return_val: Prims.eqtype).
;               return_val == FStar.UInt.uint_t n ==>
;               FStar.UInt.uint_t n == return_val ==>
;               (n > 0 ==> n >= 0) /\
;               (forall (any_result: Prims.pos).
;                   n == any_result ==>
;                   (forall (any_result: FStar.UInt.uint_t n).
;                       FStar.UInt.from_vec (FStar.BitVector.elem_vec p) == any_result ==>
;                       n - p - 1 >= 0 /\ n - p - 1 < n)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.pow2_from_vec_lemma’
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
   ;; def=FStar.UInt.fsti(255,0-257,43); use=FStar.UInt.fsti(255,0-257,43)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.pos)
       (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
       (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(256,33-256,81)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(256,53-256,54)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(256,53-256,54)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(256,53-256,54)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(256,33-256,81)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.pos)
           ;; def=FStar.UInt.fsti(53,13-255,27); use=FStar.UInt.fsti(256,33-256,81)
           (= @x0 @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(256,33-256,81)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (Tm_type U_zero))
              ;; def=Prims.fst(556,34-556,40); use=FStar.UInt.fsti(256,33-256,59)
              (= (FStar.UInt.uint_t @x0) @x4))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(256,33-256,81)
             (and
              ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(256,33-256,41)
              (or
               label_2
               ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(256,33-256,41)
               (Valid
                ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(256,33-256,41)
                (Prims.hasEq U_zero (FStar.UInt.uint_t @x0))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(256,33-256,81)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.eqtype)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(256,33-256,81)
                  (= @x5 (FStar.UInt.uint_t @x0))
                  ;; def=Prims.fst(556,31-556,32); use=FStar.UInt.fsti(256,33-256,81)
                  (= (FStar.UInt.uint_t @x0) @x5))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(256,33-256,81)
                 (and
                  (implies
                   ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(256,53-256,54)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(256,53-256,54)
                   (or
                    label_3
                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(256,53-256,54)
                    (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(256,33-256,81)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.pos)
                      ;; def=FStar.UInt.fsti(185,19-255,27); use=FStar.UInt.fsti(256,33-256,81)
                      (= @x0 @x6))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(256,33-256,81)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 (FStar.UInt.uint_t @x0))
                         ;; def=FStar.UInt.fsti(256,33-256,81); use=FStar.UInt.fsti(256,33-256,81)
                         (= (FStar.UInt.from_vec @x0 (FStar.BitVector.elem_vec @x0 @x1)) @x7))
                        ;; def=FStar.UInt.fsti(59,27-59,32); use=FStar.UInt.fsti(256,70-256,81)
                        (and
                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(256,70-256,81)
                         (or
                          label_4
                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(256,70-256,81)
                          (>=
                           (BoxInt_proj_0
                            (Prims.op_Subtraction (Prims.op_Subtraction @x0 @x1) (BoxInt 1)))
                           (BoxInt_proj_0 (BoxInt 0))))
                         ;; def=FStar.UInt.fsti(59,27-59,32); use=FStar.UInt.fsti(256,70-256,81)
                         (or
                          label_5
                          ;; def=FStar.UInt.fsti(59,27-59,32); use=FStar.UInt.fsti(256,70-256,81)
                          (<
                           (BoxInt_proj_0
                            (Prims.op_Subtraction (Prims.op_Subtraction @x0 @x1) (BoxInt 1)))
                           (BoxInt_proj_0 @x0)))))
                       :qid @query.5)))
                    :qid @query.4))))
                :qid @query.3))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.pow2_from_vec_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
; Lemma: FStar.Seq.Base.lemma_eq_elim
;;; Fact-ids: Name FStar.Seq.Base.lemma_eq_elim; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Seq.Base.fsti(188,15-188,28)
      (Valid
       ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Seq.Base.fsti(188,15-188,28)
       (FStar.Seq.Base.equal @u0 @x1 @x2 @x3)))
     ;; def=FStar.Seq.Base.fsti(189,14-189,22); use=FStar.Seq.Base.fsti(189,14-189,22)
     (= @x2 @x3))
    :pattern ((FStar.Seq.Base.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Seq.Base.lemma_eq_elim))
  :named lemma_FStar.Seq.Base.lemma_eq_elim))
; Lemma: FStar.Seq.Base.lemma_eq_intro
;;; Fact-ids: Name FStar.Seq.Base.lemma_eq_intro; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      ;; def=FStar.Seq.Base.fsti(177,16-177,37); use=FStar.Seq.Base.fsti(177,16-177,37)
      (= (FStar.Seq.Base.length @u0 @x1 @x2) (FStar.Seq.Base.length @u0 @x1 @x3))
      ;; def=FStar.Seq.Base.fsti(178,18-178,114); use=FStar.Seq.Base.fsti(178,18-178,114)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
         ;; def=FStar.Seq.Base.fsti(178,87-178,113); use=FStar.Seq.Base.fsti(178,87-178,113)
         (= (FStar.Seq.Base.index @u0 @x1 @x2 @x4) (FStar.Seq.Base.index @u0 @x1 @x3 @x4)))
        :pattern ((FStar.Seq.Base.index @u0 @x1 @x2 @x4) (FStar.Seq.Base.index @u0 @x1 @x3 @x4))
        :qid lemma_FStar.Seq.Base.lemma_eq_intro.1)))
     ;; def=FStar.Seq.Base.fsti(179,14-179,27); use=FStar.Seq.Base.fsti(179,14-179,27)
     (Valid
      ;; def=FStar.Seq.Base.fsti(179,14-179,27); use=FStar.Seq.Base.fsti(179,14-179,27)
      (FStar.Seq.Base.equal @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Seq.Base.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Seq.Base.lemma_eq_intro))
  :named lemma_FStar.Seq.Base.lemma_eq_intro))
; Lemma: FStar.Seq.Base.lemma_eq_refl
;;; Fact-ids: Name FStar.Seq.Base.lemma_eq_refl; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      ;; def=FStar.Seq.Base.fsti(183,15-183,25); use=FStar.Seq.Base.fsti(183,15-183,25)
      (= @x2 @x3))
     ;; def=FStar.Seq.Base.fsti(184,14-184,27); use=FStar.Seq.Base.fsti(184,14-184,27)
     (Valid
      ;; def=FStar.Seq.Base.fsti(184,14-184,27); use=FStar.Seq.Base.fsti(184,14-184,27)
      (FStar.Seq.Base.equal @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Seq.Base.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Seq.Base.lemma_eq_refl))
  :named lemma_FStar.Seq.Base.lemma_eq_refl))
; Lemma: FStar.UInt.inverse_aux
;;; Fact-ids: Name FStar.UInt.inverse_aux; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.UInt.fsti(196,33-196,78); use=FStar.UInt.fst(76,8-76,19)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool @x1 @x2)
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented
        ZFuel
        @x0
        (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 @x1))
       @x2)))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented
        ZFuel
        @x0
        (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 @x1))
       @x2))
    :qid lemma_FStar.UInt.inverse_aux))
  :named lemma_FStar.UInt.inverse_aux))
; Lemma: FStar.UInt.inverse_num_lemma
;;; Fact-ids: Name FStar.UInt.inverse_num_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.UInt.uint_t @x0)))
     ;; def=FStar.UInt.fsti(204,33-204,60); use=FStar.UInt.fst(83,4-83,21)
     (=
      @x1
      (FStar.UInt.from_vec.fuel_instrumented
       ZFuel
       @x0
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 @x1))))
    :pattern
     ((FStar.UInt.from_vec.fuel_instrumented
       ZFuel
       @x0
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 @x1)))
    :qid lemma_FStar.UInt.inverse_num_lemma))
  :named lemma_FStar.UInt.inverse_num_lemma))
; Lemma: FStar.UInt.inverse_vec_lemma
;;; Fact-ids: Name FStar.UInt.inverse_vec_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.BitVector.bv_t @x0)))
     ;; def=FStar.UInt.fsti(200,33-200,66); use=FStar.UInt.fst(81,4-81,21)
     (Valid
      ;; def=FStar.UInt.fsti(200,33-200,66); use=FStar.UInt.fst(81,4-81,21)
      (FStar.Seq.Base.equal
       U_zero
       Prims.bool
       @x1
       (FStar.UInt.to_vec.fuel_instrumented
        ZFuel
        @x0
        (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 @x1)))))
    :pattern
     ((FStar.UInt.to_vec.fuel_instrumented
       ZFuel
       @x0
       (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 @x1)))
    :qid lemma_FStar.UInt.inverse_vec_lemma))
  :named lemma_FStar.UInt.inverse_vec_lemma))
; Lemma: FStar.UInt.pow2_to_vec_lemma
;;; Fact-ids: Name FStar.UInt.pow2_to_vec_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
      (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.UInt.fsti(252,17-252,83); use=FStar.UInt.fst(137,8-137,25)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 (FStar.UInt.pow2_n @x0 @x1))
       @x2)
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.elem_vec
        @x0
        (Prims.op_Subtraction (Prims.op_Subtraction @x0 @x1) (BoxInt 1)))
       @x2)))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 (FStar.UInt.pow2_n @x0 @x1))
       @x2))
    :qid lemma_FStar.UInt.pow2_to_vec_lemma))
  :named lemma_FStar.UInt.pow2_to_vec_lemma))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.equal; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(166,4-166,9); use=FStar.Seq.Base.fsti(166,4-166,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.equal @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.Seq.Base.equal @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.equal))
  :named typing_FStar.Seq.Base.equal))
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (n: Prims.pos) (p: Prims.nat{p < n}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt.from_vec (FStar.BitVector.elem_vec p) = FStar.UInt.pow2_n (n - p - 1) ==>
;         p pure_result) ==>
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (n > 0 ==> n >= 0) /\
;         (forall (any_result: Prims.pos).
;             n == any_result ==>
;             (forall (any_result: FStar.UInt.uint_t n).
;                 FStar.UInt.from_vec (FStar.BitVector.elem_vec p) == any_result ==>
;                 n - p - 1 >= 0 /\ n - p - 1 < n /\
;                 (forall (return_val: p: Prims.nat{p < n}).
;                     return_val == n - p - 1 ==>
;                     (forall (any_result: FStar.UInt.uint_t n).
;                         FStar.UInt.pow2_n (n - p - 1) == any_result ==>
;                         FStar.Seq.Base.equal (FStar.UInt.to_vec (FStar.UInt.from_vec (FStar.BitVector.elem_vec
;                                       p)))
;                           (FStar.UInt.to_vec (FStar.UInt.pow2_n (n - p - 1))) /\
;                         (forall (pure_result: Prims.unit).
;                             FStar.UInt.from_vec (FStar.BitVector.elem_vec p) =
;                             FStar.UInt.pow2_n (n - p - 1) ==>
;                             p pure_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pow2_from_vec_lemma’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(144,2-144,67)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.UInt.fsti(256,33-256,81); use=FStar.UInt.fst(144,2-144,67)
              (or
               label_2
               ;; def=FStar.UInt.fsti(256,33-256,81); use=FStar.UInt.fst(144,2-144,67)
               (=
                (FStar.UInt.from_vec @x0 (FStar.BitVector.elem_vec @x0 @x1))
                (FStar.UInt.pow2_n
                 @x0
                 (Prims.op_Subtraction (Prims.op_Subtraction @x0 @x1) (BoxInt 1))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(144,2-144,67)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(144,2-144,67)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(144,2-144,67)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(144,2-144,67)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(144,2-144,67)
         (and
          (implies
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(144,38-144,39)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(144,38-144,39)
           (or
            label_3
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(144,38-144,39)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(144,2-144,67)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.pos)
              ;; def=FStar.UInt.fsti(192,21-192,22); use=FStar.UInt.fst(144,2-144,67)
              (= @x0 @x3))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(144,2-144,67)
             (and
              (implies
               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(144,38-144,39)
               (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(144,38-144,39)
               (or
                label_4
                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(144,38-144,39)
                (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(144,2-144,67)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.pos)
                  ;; def=FStar.UInt.fsti(185,19-185,20); use=FStar.UInt.fst(144,2-144,67)
                  (= @x0 @x4))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(144,2-144,67)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 (FStar.UInt.uint_t @x0))
                     ;; def=FStar.UInt.fsti(192,30-192,31); use=FStar.UInt.fst(144,2-144,67)
                     (= (FStar.UInt.from_vec @x0 (FStar.BitVector.elem_vec @x0 @x1)) @x5))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(144,2-144,67)
                    (and
                     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(144,55-144,66)
                     (or
                      label_5
                      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(144,55-144,66)
                      (>=
                       (BoxInt_proj_0
                        (Prims.op_Subtraction (Prims.op_Subtraction @x0 @x1) (BoxInt 1)))
                       (BoxInt_proj_0 (BoxInt 0))))
                     ;; def=FStar.UInt.fsti(59,27-59,32); use=FStar.UInt.fst(144,55-144,66)
                     (or
                      label_6
                      ;; def=FStar.UInt.fsti(59,27-59,32); use=FStar.UInt.fst(144,55-144,66)
                      (<
                       (BoxInt_proj_0
                        (Prims.op_Subtraction (Prims.op_Subtraction @x0 @x1) (BoxInt 1)))
                       (BoxInt_proj_0 @x0)))
                     ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(144,2-144,67)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
                         ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(144,2-144,67)
                         (= @x6 (Prims.op_Subtraction (Prims.op_Subtraction @x0 @x1) (BoxInt 1))))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(144,2-144,67)
                        (forall ((@x7 Term))
                         (! (implies
                           (and
                            (HasType @x7 (FStar.UInt.uint_t @x0))
                            ;; def=FStar.UInt.fsti(192,44-192,45); use=FStar.UInt.fst(144,2-144,67)
                            (=
                             (FStar.UInt.pow2_n
                              @x0
                              (Prims.op_Subtraction (Prims.op_Subtraction @x0 @x1) (BoxInt 1)))
                             @x7))
                           ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(144,2-144,16)
                           (and
                            ;; def=FStar.UInt.fsti(193,18-193,45); use=FStar.UInt.fst(144,2-144,16)
                            (or
                             label_7
                             ;; def=FStar.UInt.fsti(193,18-193,45); use=FStar.UInt.fst(144,2-144,16)
                             (Valid
                              ;; def=FStar.UInt.fsti(193,18-193,45); use=FStar.UInt.fst(144,2-144,16)
                              (FStar.Seq.Base.equal
                               U_zero
                               Prims.bool
                               (FStar.UInt.to_vec
                                @x0
                                (FStar.UInt.from_vec @x0 (FStar.BitVector.elem_vec @x0 @x1)))
                               (FStar.UInt.to_vec
                                @x0
                                (FStar.UInt.pow2_n
                                 @x0
                                 (Prims.op_Subtraction (Prims.op_Subtraction @x0 @x1) (BoxInt 1)))))))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(144,2-144,16)
                            (forall ((@x8 Term))
                             (! (implies
                               (and
                                (HasType @x8 Prims.unit)
                                ;; def=FStar.UInt.fsti(193,56-193,61); use=FStar.UInt.fst(144,2-144,16)
                                (=
                                 (FStar.UInt.from_vec @x0 (FStar.BitVector.elem_vec @x0 @x1))
                                 (FStar.UInt.pow2_n
                                  @x0
                                  (Prims.op_Subtraction (Prims.op_Subtraction @x0 @x1) (BoxInt 1)))))
                               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(144,2-144,16)
                               (Valid
                                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(144,2-144,16)
                                (ApplyTT @x2 @x8)))
                              :qid @query.8))))
                          :qid @query.7)))
                       :qid @query.6))))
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

; QUERY ID: (FStar.UInt.pow2_from_vec_lemma, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.ones_vec (Term) Term)
(declare-fun FStar.UInt.ones (Term) Term)
; Equation for FStar.BitVector.ones_vec
;;; Fact-ids: Name FStar.BitVector.ones_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(42,4-42,12); use=FStar.BitVector.fsti(42,4-42,12)
  (forall ((@x0 Term))
   (! (= (FStar.BitVector.ones_vec @x0) (FStar.Seq.Base.create U_zero Prims.bool @x0 (BoxBool true)))
    :pattern ((FStar.BitVector.ones_vec @x0))
    :qid equation_FStar.BitVector.ones_vec))
  :named equation_FStar.BitVector.ones_vec))
; Equation for FStar.UInt.ones
;;; Fact-ids: Name FStar.UInt.ones; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(64,4-64,8); use=FStar.UInt.fsti(64,4-64,8)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.ones @x0) (FStar.UInt.max_int @x0))
    :pattern ((FStar.UInt.ones @x0))
    :qid equation_FStar.UInt.ones))
  :named equation_FStar.UInt.ones))
; free var typing
;;; Fact-ids: Name FStar.BitVector.ones_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(42,4-42,12); use=FStar.BitVector.fsti(42,4-42,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.pos)
     (HasType (FStar.BitVector.ones_vec @x0) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.ones_vec @x0))
    :qid typing_FStar.BitVector.ones_vec))
  :named typing_FStar.BitVector.ones_vec))
; free var typing
;;; Fact-ids: Name FStar.UInt.ones; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(64,4-64,8); use=FStar.UInt.fsti(64,4-64,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.ones @x0) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.ones @x0))
    :qid typing_FStar.UInt.ones))
  :named typing_FStar.UInt.ones))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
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
 (! ;; def=FStar.UInt.fsti(260,18-260,22); use=FStar.UInt.fsti(260,2-260,7)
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

; Encoding query formula : forall (n: Prims.pos) (i: Prims.nat{i < n}) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (n > 0 ==> n >= 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (n > 0 ==> n >= 0) /\
;       (forall (any_result: Prims.pos).
;           n == any_result ==>
;           (forall (any_result: FStar.UInt.uint_t n).
;               FStar.UInt.ones n == any_result ==>
;               (forall (any_result: FStar.BitVector.bv_t n).
;                   FStar.UInt.to_vec (FStar.UInt.ones n) == any_result ==>
;                   (forall (return_val: FStar.BitVector.bv_t n).
;                       return_val == FStar.UInt.to_vec (FStar.UInt.ones n) ==>
;                       FStar.UInt.to_vec (FStar.UInt.ones n) == return_val ==>
;                       (i < n ==> i < FStar.Seq.Base.length (FStar.UInt.to_vec (FStar.UInt.ones n))) /\
;                       (forall (any_result: i: Prims.nat{i < n}).
;                           i == any_result ==>
;                           (forall (any_result: Prims.bool).
;                               FStar.Seq.Base.index (FStar.UInt.to_vec (FStar.UInt.ones n)) i ==
;                               any_result ==>
;                               i < n ==> i < FStar.Seq.Base.length FStar.BitVector.ones_vec)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.ones_to_vec_lemma’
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
   ;; def=FStar.UInt.fsti(259,0-262,44); use=FStar.UInt.fsti(259,0-262,44)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.pos)
       (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
       (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(261,17-261,66)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(261,37-261,38)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(261,37-261,38)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(261,37-261,38)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(261,17-261,66)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.pos)
           ;; def=FStar.UInt.fsti(181,17-259,25); use=FStar.UInt.fsti(261,17-261,66)
           (= @x0 @x3))
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(261,17-261,66)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(261,37-261,38)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(261,37-261,38)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(261,37-261,38)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(261,17-261,66)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.pos)
               ;; def=FStar.UInt.fsti(64,10-259,25); use=FStar.UInt.fsti(261,17-261,66)
               (= @x0 @x4))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(261,17-261,66)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 (FStar.UInt.uint_t @x0))
                  ;; def=FStar.UInt.fsti(181,25-261,39); use=FStar.UInt.fsti(261,17-261,66)
                  (= (FStar.UInt.ones @x0) @x5))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(261,17-261,66)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 (FStar.BitVector.bv_t @x0))
                     ;; def=FStar.UInt.fsti(181,45-261,40); use=FStar.UInt.fsti(261,23-261,40)
                     (= (FStar.UInt.to_vec @x0 (FStar.UInt.ones @x0)) @x6))
                    ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(261,17-261,66)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 (FStar.BitVector.bv_t @x0))
                        ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(261,17-261,66)
                        (= @x7 (FStar.UInt.to_vec @x0 (FStar.UInt.ones @x0)))
                        ;; def=FStar.Seq.Base.fsti(32,23-32,24); use=FStar.UInt.fsti(261,17-261,66)
                        (= (FStar.UInt.to_vec @x0 (FStar.UInt.ones @x0)) @x7))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(261,17-261,66)
                       (and
                        (implies
                         ;; def=FStar.UInt.fsti(259,39-259,44); use=FStar.UInt.fsti(261,41-261,42)
                         (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x0))
                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fsti(261,41-261,42)
                         (or
                          label_3
                          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fsti(261,41-261,42)
                          (<
                           (BoxInt_proj_0 @x1)
                           (BoxInt_proj_0
                            (FStar.Seq.Base.length
                             U_zero
                             Prims.bool
                             (FStar.UInt.to_vec @x0 (FStar.UInt.ones @x0)))))))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(261,17-261,66)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
                            ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.UInt.fsti(261,17-261,66)
                            (= @x1 @x8))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(261,17-261,66)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 Prims.bool)
                               ;; def=FStar.UInt.fsti(261,17-261,66); use=FStar.UInt.fsti(261,17-261,66)
                               (=
                                (FStar.Seq.Base.index
                                 U_zero
                                 Prims.bool
                                 (FStar.UInt.to_vec @x0 (FStar.UInt.ones @x0))
                                 @x1)
                                @x9)
                               ;; def=FStar.UInt.fsti(259,39-259,44); use=FStar.UInt.fsti(261,65-261,66)
                               (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x0)))
                              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fsti(261,65-261,66)
                              (or
                               label_4
                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fsti(261,65-261,66)
                               (<
                                (BoxInt_proj_0 @x1)
                                (BoxInt_proj_0
                                 (FStar.Seq.Base.length
                                  U_zero
                                  Prims.bool
                                  (FStar.BitVector.ones_vec @x0))))))
                             :qid @query.7)))
                          :qid @query.6))))
                      :qid @query.5)))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.ones_to_vec_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; n : Prims.pos (Prims.pos)
(declare-fun x_f26957a7e62b271a8736230b1e9c83c1_0 () Term)
; binder_x_f26957a7e62b271a8736230b1e9c83c1_0
;;; Fact-ids: 
(assert
 (! (HasType x_f26957a7e62b271a8736230b1e9c83c1_0 Prims.pos)
  :named binder_x_f26957a7e62b271a8736230b1e9c83c1_0))
; i : i: Prims.nat{i < n} (i: Prims.nat{i < n})
(declare-fun x_a6ca6afaf28feca12f50f23fc064a6db_1 () Term)
(declare-fun Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(259,33-259,45); use=FStar.UInt.fst(146,8-146,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt.fsti(259,39-259,44); use=FStar.UInt.fst(146,8-146,25)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 x_f26957a7e62b271a8736230b1e9c83c1_0))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c))
    :qid refinement_interpretation_Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c))
  :named refinement_interpretation_Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c))
; haseq for Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_f61c88f7b091b2f36e8249b0c1c7337c))
; binder_x_a6ca6afaf28feca12f50f23fc064a6db_1
;;; Fact-ids: 
(assert
 (! (HasType x_a6ca6afaf28feca12f50f23fc064a6db_1 Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c)
  :named binder_x_a6ca6afaf28feca12f50f23fc064a6db_1))
; Uninterpreted function symbol for impure function
(declare-fun FStar.UInt.ones_to_vec_lemma (Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.UInt.ones_to_vec_lemma@tok () Term)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       FStar.Seq.Base.index (FStar.UInt.to_vec (FStar.UInt.ones n)) i =
;       FStar.Seq.Base.index FStar.BitVector.ones_vec i ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (i = n - 1 == true ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(i = n - 1 = true) ==>
;         (forall (b: Prims.bool).
;             i = n - 1 == b ==>
;             n - 1 > 0 /\
;             (forall (return_val: Prims.pos).
;                 return_val == n - 1 ==>
;                 (i < n ==> i < n - 1 /\ (n - 1 << n \/ n - 1 === n /\ i << i)) /\
;                 (forall (any_result: i: Prims.nat{i < n}).
;                     i == any_result ==>
;                     (forall (pure_result: Prims.unit).
;                         FStar.Seq.Base.index (FStar.UInt.to_vec (FStar.UInt.ones (n - 1))) i =
;                         FStar.Seq.Base.index FStar.BitVector.ones_vec i ==>
;                         k pure_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec ones_to_vec_lemma’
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
   ;; def=FStar.UInt.fst(147,2-147,56); use=FStar.UInt.fst(147,2-147,56)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(147,2-147,56)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.UInt.fsti(261,17-261,66); use=FStar.UInt.fst(147,2-147,56)
           (or
            label_2
            ;; def=FStar.UInt.fsti(261,17-261,66); use=FStar.UInt.fst(147,2-147,56)
            (=
             (FStar.Seq.Base.index
              U_zero
              Prims.bool
              (FStar.UInt.to_vec
               x_f26957a7e62b271a8736230b1e9c83c1_0
               (FStar.UInt.ones x_f26957a7e62b271a8736230b1e9c83c1_0))
              x_a6ca6afaf28feca12f50f23fc064a6db_1)
             (FStar.Seq.Base.index
              U_zero
              Prims.bool
              (FStar.BitVector.ones_vec x_f26957a7e62b271a8736230b1e9c83c1_0)
              x_a6ca6afaf28feca12f50f23fc064a6db_1))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(147,2-147,56)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(147,2-147,56)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(147,2-147,56)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(147,2-147,56)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(147,2-147,56)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(147,2-147,56)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.UInt.fst(147,2-147,56)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.UInt.fst(147,2-147,56)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(147,2-147,56)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(147,2-147,56)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fst(147,2-147,56)
         (and
          (implies
           ;; def=FStar.UInt.fst(147,5-147,14); use=FStar.UInt.fst(147,5-147,14)
           (=
            (Prims.op_Equality
             Prims.int
             x_a6ca6afaf28feca12f50f23fc064a6db_1
             (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
            (BoxBool true))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(147,2-147,56)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(147,2-147,56)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(147,2-147,56)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fst(147,2-147,56)
           (not
            ;; def=FStar.UInt.fst(147,5-147,14); use=FStar.UInt.fst(147,5-147,14)
            (=
             (Prims.op_Equality
              Prims.int
              x_a6ca6afaf28feca12f50f23fc064a6db_1
              (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
             (BoxBool true)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.UInt.fst(147,2-147,56)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.bool)
               ;; def=FStar.UInt.fst(147,5-147,56); use=FStar.UInt.fst(147,5-147,56)
               (=
                (Prims.op_Equality
                 Prims.int
                 x_a6ca6afaf28feca12f50f23fc064a6db_1
                 (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
                @x2))
              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(147,2-147,56)
              (and
               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(147,47-147,54)
               (or
                label_3
                ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(147,47-147,54)
                (>
                 (BoxInt_proj_0
                  (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
                 (BoxInt_proj_0 (BoxInt 0))))
               ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(147,2-147,56)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 Prims.pos)
                   ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(147,2-147,56)
                   (= @x3 (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(147,2-147,56)
                  (and
                   (implies
                    ;; def=FStar.UInt.fsti(259,39-259,44); use=FStar.UInt.fst(147,55-147,56)
                    (<
                     (BoxInt_proj_0 x_a6ca6afaf28feca12f50f23fc064a6db_1)
                     (BoxInt_proj_0 x_f26957a7e62b271a8736230b1e9c83c1_0))
                    ;; def=FStar.UInt.fst(146,27-147,56); use=FStar.UInt.fst(147,55-147,56)
                    (and
                     ;; def=FStar.UInt.fsti(259,39-259,44); use=FStar.UInt.fst(147,55-147,56)
                     (or
                      label_4
                      ;; def=FStar.UInt.fsti(259,39-259,44); use=FStar.UInt.fst(147,55-147,56)
                      (<
                       (BoxInt_proj_0 x_a6ca6afaf28feca12f50f23fc064a6db_1)
                       (BoxInt_proj_0
                        (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))))
                     ;; def=FStar.UInt.fst(146,27-147,56); use=FStar.UInt.fst(147,55-147,56)
                     (or
                      label_5
                      ;; def=FStar.UInt.fst(147,2-147,56); use=FStar.UInt.fst(147,55-147,56)
                      (Valid
                       ;; def=FStar.UInt.fst(147,2-147,56); use=FStar.UInt.fst(147,55-147,56)
                       (Prims.precedes
                        U_zero
                        U_zero
                        Prims.pos
                        Prims.pos
                        (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))
                        x_f26957a7e62b271a8736230b1e9c83c1_0))
                      ;; def=FStar.UInt.fst(146,27-147,56); use=FStar.UInt.fst(147,55-147,56)
                      (and
                       ;; def=FStar.UInt.fst(146,27-146,28); use=FStar.UInt.fst(147,55-147,56)
                       (Valid
                        ;; def=FStar.UInt.fst(146,27-146,28); use=FStar.UInt.fst(147,55-147,56)
                        (Prims.op_Equals_Equals_Equals
                         U_zero
                         Prims.pos
                         Prims.pos
                         (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))
                         x_f26957a7e62b271a8736230b1e9c83c1_0))
                       ;; def=FStar.UInt.fst(147,2-147,56); use=FStar.UInt.fst(147,55-147,56)
                       (Valid
                        ;; def=FStar.UInt.fst(147,2-147,56); use=FStar.UInt.fst(147,55-147,56)
                        (Prims.precedes
                         U_zero
                         U_zero
                         Prims.nat
                         Prims.nat
                         x_a6ca6afaf28feca12f50f23fc064a6db_1
                         x_a6ca6afaf28feca12f50f23fc064a6db_1))))))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(147,2-147,56)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Tm_refine_f61c88f7b091b2f36e8249b0c1c7337c)
                       ;; def=FStar.UInt.fsti(259,33-259,34); use=FStar.UInt.fst(147,2-147,56)
                       (= x_a6ca6afaf28feca12f50f23fc064a6db_1 @x4))
                      ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(147,28-147,45)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 Prims.unit)
                          ;; def=FStar.UInt.fsti(261,17-261,66); use=FStar.UInt.fst(147,28-147,45)
                          (=
                           (FStar.Seq.Base.index
                            U_zero
                            Prims.bool
                            (FStar.UInt.to_vec
                             (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))
                             (FStar.UInt.ones
                              (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))))
                            x_a6ca6afaf28feca12f50f23fc064a6db_1)
                           (FStar.Seq.Base.index
                            U_zero
                            Prims.bool
                            (FStar.BitVector.ones_vec
                             (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
                            x_a6ca6afaf28feca12f50f23fc064a6db_1)))
                         ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(147,28-147,45)
                         (Valid
                          ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(147,28-147,45)
                          (ApplyTT @x1 @x5)))
                        :qid @query.8)))
                     :qid @query.7))))
                 :qid @query.6))))
             :qid @query.5)))))
        :qid @query.2)))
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

; QUERY ID: (FStar.UInt.ones_to_vec_lemma, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_0beda406e5cada6b8351be6cbef87b07 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(146,27-147,56); use=FStar.UInt.fst(146,27-147,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_0beda406e5cada6b8351be6cbef87b07 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0beda406e5cada6b8351be6cbef87b07 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0beda406e5cada6b8351be6cbef87b07))
  :named refinement_kinding_Tm_refine_0beda406e5cada6b8351be6cbef87b07))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(146,27-147,56); use=FStar.UInt.fst(146,27-147,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0beda406e5cada6b8351be6cbef87b07 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt.fsti(259,39-259,44); use=FStar.UInt.fst(146,8-146,25)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))
      ;; def=FStar.UInt.fst(146,27-147,56); use=FStar.UInt.fst(146,27-147,56)
      ;; def=FStar.UInt.fst(146,27-147,56); use=FStar.UInt.fst(146,27-147,56)
      (or
       ;; def=FStar.UInt.fst(147,2-147,56); use=FStar.UInt.fst(147,2-147,56)
       (Valid
        ;; def=FStar.UInt.fst(147,2-147,56); use=FStar.UInt.fst(147,2-147,56)
        (Prims.precedes U_zero U_zero Prims.pos Prims.pos @x2 @x3))
       ;; def=FStar.UInt.fst(146,27-147,56); use=FStar.UInt.fst(146,27-147,56)
       (and
        ;; def=FStar.UInt.fst(146,27-146,28); use=FStar.UInt.fst(146,27-146,28)
        (Valid
         ;; def=FStar.UInt.fst(146,27-146,28); use=FStar.UInt.fst(146,27-146,28)
         (Prims.op_Equals_Equals_Equals U_zero Prims.pos Prims.pos @x2 @x3))
        ;; def=FStar.UInt.fst(147,2-147,56); use=FStar.UInt.fst(147,2-147,56)
        (Valid
         ;; def=FStar.UInt.fst(147,2-147,56); use=FStar.UInt.fst(147,2-147,56)
         (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x1 @x4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0beda406e5cada6b8351be6cbef87b07 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_0beda406e5cada6b8351be6cbef87b07))
  :named refinement_interpretation_Tm_refine_0beda406e5cada6b8351be6cbef87b07))
; haseq for Tm_refine_0beda406e5cada6b8351be6cbef87b07
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(146,27-147,56); use=FStar.UInt.fst(146,27-147,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0beda406e5cada6b8351be6cbef87b07 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0beda406e5cada6b8351be6cbef87b07 @x0 @x1 @x2))))
    :qid haseqTm_refine_0beda406e5cada6b8351be6cbef87b07))
  :named haseqTm_refine_0beda406e5cada6b8351be6cbef87b07))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(260,18-260,22); use=FStar.UInt.fst(146,8-146,25)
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

; Encoding query formula : forall (n: Prims.pos)
;   (i: Prims.nat{i < n})
;   (n: Prims.pos)
;   (i: (i: Prims.nat{i < n}){n << n \/ n === n /\ i << i})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (n > 0 ==> n >= 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (n > 0 ==> n >= 0) /\
;       (forall (any_result: Prims.pos).
;           n == any_result ==>
;           (forall (any_result: FStar.UInt.uint_t n).
;               FStar.UInt.ones n == any_result ==>
;               (forall (any_result: FStar.BitVector.bv_t n).
;                   FStar.UInt.to_vec (FStar.UInt.ones n) == any_result ==>
;                   (forall (return_val: FStar.BitVector.bv_t n).
;                       return_val == FStar.UInt.to_vec (FStar.UInt.ones n) ==>
;                       FStar.UInt.to_vec (FStar.UInt.ones n) == return_val ==>
;                       (i < n /\ (n << n \/ n === n /\ i << i) ==>
;                         i < FStar.Seq.Base.length (FStar.UInt.to_vec (FStar.UInt.ones n))) /\
;                       (forall (any_result: i: (i: Prims.nat{i < n}){n << n \/ n === n /\ i << i}).
;                           i == any_result ==>
;                           (forall (any_result: Prims.bool).
;                               FStar.Seq.Base.index (FStar.UInt.to_vec (FStar.UInt.ones n)) i ==
;                               any_result ==>
;                               i < n /\ (n << n \/ n === n /\ i << i) ==>
;                               i < FStar.Seq.Base.length FStar.BitVector.ones_vec)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec ones_to_vec_lemma’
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
   ;; def=FStar.UInt.fst(146,0-147,56); use=FStar.UInt.fst(146,0-147,56)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 Prims.pos)
       (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
       (HasType @x2 Prims.pos)
       (HasType @x3 (Tm_refine_0beda406e5cada6b8351be6cbef87b07 @x2 @x0 @x1))
       (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(146,8-146,25)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(146,8-146,25)
        (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(261,37-261,38)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(146,8-146,25)
         (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(146,8-146,25)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.pos)
           ;; def=FStar.UInt.fsti(181,17-259,25); use=FStar.UInt.fst(146,8-146,25)
           (= @x2 @x5))
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(146,8-146,25)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(146,8-146,25)
            (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(261,37-261,38)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(146,8-146,25)
             (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(146,8-146,25)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 Prims.pos)
               ;; def=FStar.UInt.fsti(64,10-259,25); use=FStar.UInt.fst(146,8-146,25)
               (= @x2 @x6))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(146,8-146,25)
              (forall ((@x7 Term))
               (! (implies
                 (and
                  (HasType @x7 (FStar.UInt.uint_t @x2))
                  ;; def=FStar.UInt.fsti(181,25-261,39); use=FStar.UInt.fst(146,8-146,25)
                  (= (FStar.UInt.ones @x2) @x7))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(146,8-146,25)
                 (forall ((@x8 Term))
                  (! (implies
                    (and
                     (HasType @x8 (FStar.BitVector.bv_t @x2))
                     ;; def=FStar.UInt.fsti(181,45-261,40); use=FStar.UInt.fst(146,8-146,25)
                     (= (FStar.UInt.to_vec @x2 (FStar.UInt.ones @x2)) @x8))
                    ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(146,8-146,25)
                    (forall ((@x9 Term))
                     (! (implies
                       (and
                        (HasType @x9 (FStar.BitVector.bv_t @x2))
                        ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(146,8-146,25)
                        (= @x9 (FStar.UInt.to_vec @x2 (FStar.UInt.ones @x2)))
                        ;; def=FStar.Seq.Base.fsti(32,23-32,24); use=FStar.UInt.fst(146,8-146,25)
                        (= (FStar.UInt.to_vec @x2 (FStar.UInt.ones @x2)) @x9))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(146,8-146,25)
                       (and
                        (implies
                         ;; def=FStar.UInt.fst(146,27-147,56); use=FStar.UInt.fst(146,8-146,25)
                         (and
                          ;; def=FStar.UInt.fsti(259,39-259,44); use=FStar.UInt.fst(146,8-146,25)
                          (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x2))
                          ;; def=FStar.UInt.fst(146,27-147,56); use=FStar.UInt.fst(146,8-146,25)
                          ;; def=FStar.UInt.fst(146,27-147,56); use=FStar.UInt.fst(146,8-146,25)
                          (or
                           ;; def=FStar.UInt.fst(147,2-147,56); use=FStar.UInt.fst(146,8-146,25)
                           (Valid
                            ;; def=FStar.UInt.fst(147,2-147,56); use=FStar.UInt.fst(146,8-146,25)
                            (Prims.precedes U_zero U_zero Prims.pos Prims.pos @x2 @x0))
                           ;; def=FStar.UInt.fst(146,27-147,56); use=FStar.UInt.fst(146,8-146,25)
                           (and
                            ;; def=FStar.UInt.fst(146,27-146,28); use=FStar.UInt.fst(146,8-146,25)
                            (Valid
                             ;; def=FStar.UInt.fst(146,27-146,28); use=FStar.UInt.fst(146,8-146,25)
                             (Prims.op_Equals_Equals_Equals U_zero Prims.pos Prims.pos @x2 @x0))
                            ;; def=FStar.UInt.fst(147,2-147,56); use=FStar.UInt.fst(146,8-146,25)
                            (Valid
                             ;; def=FStar.UInt.fst(147,2-147,56); use=FStar.UInt.fst(146,8-146,25)
                             (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x3 @x1)))))
                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fsti(261,41-261,42)
                         (or
                          label_3
                          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(146,8-146,25)
                          (<
                           (BoxInt_proj_0 @x3)
                           (BoxInt_proj_0
                            (FStar.Seq.Base.length
                             U_zero
                             Prims.bool
                             (FStar.UInt.to_vec @x2 (FStar.UInt.ones @x2)))))))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(146,8-146,25)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType @x10 (Tm_refine_0beda406e5cada6b8351be6cbef87b07 @x2 @x0 @x1))
                            ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.UInt.fst(146,8-146,25)
                            (= @x3 @x10))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(146,8-146,25)
                           (forall ((@x11 Term))
                            (! (implies
                              (and
                               (HasType @x11 Prims.bool)
                               ;; def=FStar.UInt.fst(146,8-146,25); use=FStar.UInt.fst(146,8-146,25)
                               (=
                                (FStar.Seq.Base.index
                                 U_zero
                                 Prims.bool
                                 (FStar.UInt.to_vec @x2 (FStar.UInt.ones @x2))
                                 @x3)
                                @x11)
                               ;; def=FStar.UInt.fsti(259,39-259,44); use=FStar.UInt.fst(146,8-146,25)
                               (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x2))
                               ;; def=FStar.UInt.fst(146,27-147,56); use=FStar.UInt.fst(146,8-146,25)
                               ;; def=FStar.UInt.fst(146,27-147,56); use=FStar.UInt.fst(146,8-146,25)
                               (or
                                ;; def=FStar.UInt.fst(147,2-147,56); use=FStar.UInt.fst(146,8-146,25)
                                (Valid
                                 ;; def=FStar.UInt.fst(147,2-147,56); use=FStar.UInt.fst(146,8-146,25)
                                 (Prims.precedes U_zero U_zero Prims.pos Prims.pos @x2 @x0))
                                ;; def=FStar.UInt.fst(146,27-147,56); use=FStar.UInt.fst(146,8-146,25)
                                (and
                                 ;; def=FStar.UInt.fst(146,27-146,28); use=FStar.UInt.fst(146,8-146,25)
                                 (Valid
                                  ;; def=FStar.UInt.fst(146,27-146,28); use=FStar.UInt.fst(146,8-146,25)
                                  (Prims.op_Equals_Equals_Equals U_zero Prims.pos Prims.pos @x2 @x0))
                                 ;; def=FStar.UInt.fst(147,2-147,56); use=FStar.UInt.fst(146,8-146,25)
                                 (Valid
                                  ;; def=FStar.UInt.fst(147,2-147,56); use=FStar.UInt.fst(146,8-146,25)
                                  (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x3 @x1)))))
                              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fsti(261,65-261,66)
                              (or
                               label_4
                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(146,8-146,25)
                               (<
                                (BoxInt_proj_0 @x3)
                                (BoxInt_proj_0
                                 (FStar.Seq.Base.length
                                  U_zero
                                  Prims.bool
                                  (FStar.BitVector.ones_vec @x2))))))
                             :qid @query.7)))
                          :qid @query.6))))
                      :qid @query.5)))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.ones_to_vec_lemma, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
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
 (! ;; def=FStar.UInt.fsti(265,18-265,22); use=FStar.UInt.fsti(265,2-265,7)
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
; Encoding query formula : forall (n: Prims.pos) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (n > 0 ==> n >= 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (forall (any_result: Type0).
;           FStar.UInt.uint_t n == any_result ==>
;           Prims.hasEq (FStar.UInt.uint_t n) /\
;           (forall (return_val: Prims.eqtype).
;               return_val == FStar.UInt.uint_t n ==>
;               FStar.UInt.uint_t n == return_val ==>
;               (n > 0 ==> n >= 0) /\
;               (forall (any_result: Prims.pos).
;                   n == any_result ==>
;                   (forall (any_result: FStar.UInt.uint_t n).
;                       FStar.UInt.from_vec FStar.BitVector.ones_vec == any_result ==>
;                       n > 0 ==> n >= 0)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.ones_from_vec_lemma’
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
   ;; def=FStar.UInt.fsti(264,0-266,41); use=FStar.UInt.fsti(264,0-266,41)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.pos) (HasType @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(265,33-265,64)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(265,53-265,54)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(265,53-265,54)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(265,53-265,54)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(265,33-265,64)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Prims.pos)
           ;; def=FStar.UInt.fsti(53,13-264,27); use=FStar.UInt.fsti(265,33-265,64)
           (= @x0 @x2))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(265,33-265,64)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (Tm_type U_zero))
              ;; def=Prims.fst(556,34-556,40); use=FStar.UInt.fsti(265,33-265,57)
              (= (FStar.UInt.uint_t @x0) @x3))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(265,33-265,64)
             (and
              ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(265,33-265,41)
              (or
               label_2
               ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(265,33-265,41)
               (Valid
                ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(265,33-265,41)
                (Prims.hasEq U_zero (FStar.UInt.uint_t @x0))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(265,33-265,64)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.eqtype)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(265,33-265,64)
                  (= @x4 (FStar.UInt.uint_t @x0))
                  ;; def=Prims.fst(556,31-556,32); use=FStar.UInt.fsti(265,33-265,64)
                  (= (FStar.UInt.uint_t @x0) @x4))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(265,33-265,64)
                 (and
                  (implies
                   ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(265,53-265,54)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(265,53-265,54)
                   (or
                    label_3
                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(265,53-265,54)
                    (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(265,33-265,64)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (HasType @x5 Prims.pos)
                      ;; def=FStar.UInt.fsti(185,19-264,27); use=FStar.UInt.fsti(265,33-265,64)
                      (= @x0 @x5))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(265,33-265,64)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 (FStar.UInt.uint_t @x0))
                         ;; def=FStar.UInt.fsti(265,33-265,64); use=FStar.UInt.fsti(265,33-265,64)
                         (= (FStar.UInt.from_vec @x0 (FStar.BitVector.ones_vec @x0)) @x6)
                         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(265,63-265,64)
                         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(265,63-265,64)
                        (or
                         label_4
                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(265,63-265,64)
                         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                       :qid @query.5)))
                    :qid @query.4))))
                :qid @query.3))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.ones_from_vec_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.UInt.ones_to_vec_lemma
;;; Fact-ids: Name FStar.UInt.ones_to_vec_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.UInt.fsti(261,17-261,66); use=FStar.UInt.fst(146,8-146,25)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 (FStar.UInt.ones @x0))
       @x1)
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.ones_vec @x0) @x1)))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 (FStar.UInt.ones @x0))
       @x1))
    :qid lemma_FStar.UInt.ones_to_vec_lemma))
  :named lemma_FStar.UInt.ones_to_vec_lemma))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt.from_vec FStar.BitVector.ones_vec = FStar.UInt.ones n ==> p pure_result) ==>
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (n > 0 ==> n >= 0) /\
;         (forall (any_result: Prims.pos).
;             n == any_result ==>
;             (forall (any_result: FStar.UInt.uint_t n).
;                 FStar.UInt.from_vec FStar.BitVector.ones_vec == any_result ==>
;                 (n > 0 ==> n >= 0) /\
;                 (forall (any_result: Prims.pos).
;                     n == any_result ==>
;                     (forall (any_result: FStar.UInt.uint_t n).
;                         FStar.UInt.ones n == any_result ==>
;                         FStar.Seq.Base.equal (FStar.UInt.to_vec (FStar.UInt.from_vec FStar.BitVector.ones_vec
;                                 ))
;                           (FStar.UInt.to_vec (FStar.UInt.ones n)) /\
;                         (forall (pure_result: Prims.unit).
;                             FStar.UInt.from_vec FStar.BitVector.ones_vec = FStar.UInt.ones n ==>
;                             p pure_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ones_from_vec_lemma’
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
      (HasType @x0 Prims.pos)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(150,2-150,50)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.UInt.fsti(265,33-265,64); use=FStar.UInt.fst(150,2-150,50)
              (or
               label_2
               ;; def=FStar.UInt.fsti(265,33-265,64); use=FStar.UInt.fst(150,2-150,50)
               (= (FStar.UInt.from_vec @x0 (FStar.BitVector.ones_vec @x0)) (FStar.UInt.ones @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(150,2-150,50)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(150,2-150,50)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(150,2-150,50)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(150,2-150,50)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(150,2-150,50)
         (and
          (implies
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(150,38-150,39)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(150,38-150,39)
           (or
            label_3
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(150,38-150,39)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(150,2-150,50)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.pos)
              ;; def=FStar.UInt.fsti(192,21-192,22); use=FStar.UInt.fst(150,2-150,50)
              (= @x0 @x2))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(150,2-150,50)
             (and
              (implies
               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(150,38-150,39)
               (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(150,38-150,39)
               (or
                label_4
                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(150,38-150,39)
                (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(150,2-150,50)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 Prims.pos)
                  ;; def=FStar.UInt.fsti(185,19-185,20); use=FStar.UInt.fst(150,2-150,50)
                  (= @x0 @x3))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(150,2-150,50)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (FStar.UInt.uint_t @x0))
                     ;; def=FStar.UInt.fsti(192,30-192,31); use=FStar.UInt.fst(150,2-150,50)
                     (= (FStar.UInt.from_vec @x0 (FStar.BitVector.ones_vec @x0)) @x4))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(150,2-150,50)
                    (and
                     (implies
                      ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(150,48-150,49)
                      (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(150,48-150,49)
                      (or
                       label_5
                       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(150,48-150,49)
                       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(150,2-150,50)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 Prims.pos)
                         ;; def=FStar.UInt.fsti(64,10-64,11); use=FStar.UInt.fst(150,2-150,50)
                         (= @x0 @x5))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(150,2-150,50)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 (FStar.UInt.uint_t @x0))
                            ;; def=FStar.UInt.fsti(192,44-192,45); use=FStar.UInt.fst(150,2-150,50)
                            (= (FStar.UInt.ones @x0) @x6))
                           ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(150,2-150,16)
                           (and
                            ;; def=FStar.UInt.fsti(193,18-193,45); use=FStar.UInt.fst(150,2-150,16)
                            (or
                             label_6
                             ;; def=FStar.UInt.fsti(193,18-193,45); use=FStar.UInt.fst(150,2-150,16)
                             (Valid
                              ;; def=FStar.UInt.fsti(193,18-193,45); use=FStar.UInt.fst(150,2-150,16)
                              (FStar.Seq.Base.equal
                               U_zero
                               Prims.bool
                               (FStar.UInt.to_vec
                                @x0
                                (FStar.UInt.from_vec @x0 (FStar.BitVector.ones_vec @x0)))
                               (FStar.UInt.to_vec @x0 (FStar.UInt.ones @x0)))))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(150,2-150,16)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Prims.unit)
                                ;; def=FStar.UInt.fsti(193,56-193,61); use=FStar.UInt.fst(150,2-150,16)
                                (=
                                 (FStar.UInt.from_vec @x0 (FStar.BitVector.ones_vec @x0))
                                 (FStar.UInt.ones @x0)))
                               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(150,2-150,16)
                               (Valid
                                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(150,2-150,16)
                                (ApplyTT @x1 @x7)))
                              :qid @query.8))))
                          :qid @query.7)))
                       :qid @query.6))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.ones_from_vec_lemma, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (i: Prims.nat{i < n}).
;   (* - Could not prove post-condition *)
;   (n > 0 ==> n >= 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (forall (any_result: FStar.BitVector.bv_t n).
;           FStar.UInt.to_vec a == any_result ==>
;           (forall (return_val: FStar.BitVector.bv_t n).
;               return_val == FStar.UInt.to_vec a ==>
;               FStar.UInt.to_vec a == return_val ==>
;               i < n ==> i < FStar.Seq.Base.length (FStar.UInt.to_vec a))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let nth’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(271,2-271,23)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(271,17-271,18)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(271,17-271,18)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(271,17-271,18)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(271,2-271,23)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.pos)
           ;; def=FStar.UInt.fsti(181,17-270,11); use=FStar.UInt.fsti(271,2-271,23)
           (= @x0 @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(271,2-271,23)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (FStar.BitVector.bv_t @x0))
              ;; def=FStar.UInt.fsti(181,45-271,21); use=FStar.UInt.fsti(271,8-271,21)
              (= (FStar.UInt.to_vec @x0 @x1) @x4))
             ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(271,2-271,23)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 (FStar.BitVector.bv_t @x0))
                 ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(271,2-271,23)
                 (= @x5 (FStar.UInt.to_vec @x0 @x1))
                 ;; def=FStar.Seq.Base.fsti(32,23-32,24); use=FStar.UInt.fsti(271,2-271,23)
                 (= (FStar.UInt.to_vec @x0 @x1) @x5)
                 ;; def=FStar.UInt.fsti(270,37-270,42); use=FStar.UInt.fsti(271,22-271,23)
                 (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x0)))
                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fsti(271,22-271,23)
                (or
                 label_2
                 ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fsti(271,22-271,23)
                 (<
                  (BoxInt_proj_0 @x2)
                  (BoxInt_proj_0
                   (FStar.Seq.Base.length U_zero Prims.bool (FStar.UInt.to_vec @x0 @x1))))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.nth, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let nth’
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
       (HasType @x0 Prims.pos)
       ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(271,2-271,23)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(270,27-270,28)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(271,2-271,23)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt.nth, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.nth (Term Term Term) Term)
; Equation for FStar.UInt.nth
;;; Fact-ids: Name FStar.UInt.nth; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(270,4-270,7); use=FStar.UInt.fsti(270,4-270,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.nth @x0 @x1 @x2)
     (FStar.Seq.Base.index U_zero Prims.bool (FStar.UInt.to_vec @x0 @x1) @x2))
    :pattern ((FStar.UInt.nth @x0 @x1 @x2))
    :qid equation_FStar.UInt.nth))
  :named equation_FStar.UInt.nth))
; free var typing
;;; Fact-ids: Name FStar.UInt.nth; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(270,4-270,7); use=FStar.UInt.fsti(270,4-270,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     (HasType (FStar.UInt.nth @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.UInt.nth @x0 @x1 @x2))
    :qid typing_FStar.UInt.nth))
  :named typing_FStar.UInt.nth))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_fbb538fd82b0420825a0dac7871cdf04 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(274,18-274,58); use=FStar.UInt.fsti(274,2-274,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_fbb538fd82b0420825a0dac7871cdf04 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fbb538fd82b0420825a0dac7871cdf04 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fbb538fd82b0420825a0dac7871cdf04))
  :named refinement_kinding_Tm_refine_fbb538fd82b0420825a0dac7871cdf04))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(274,18-274,58); use=FStar.UInt.fsti(274,2-274,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fbb538fd82b0420825a0dac7871cdf04 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.UInt.fsti(274,18-274,58); use=FStar.UInt.fsti(274,2-274,7)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2))
         ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fsti(274,2-274,7)
         (= (FStar.UInt.nth @x2 @x3 @x5) (FStar.UInt.nth @x2 @x4 @x5)))
        :qid refinement_interpretation_Tm_refine_fbb538fd82b0420825a0dac7871cdf04.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fbb538fd82b0420825a0dac7871cdf04 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_fbb538fd82b0420825a0dac7871cdf04))
  :named refinement_interpretation_Tm_refine_fbb538fd82b0420825a0dac7871cdf04))
; haseq for Tm_refine_fbb538fd82b0420825a0dac7871cdf04
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(274,18-274,58); use=FStar.UInt.fsti(274,2-274,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fbb538fd82b0420825a0dac7871cdf04 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fbb538fd82b0420825a0dac7871cdf04 @x0 @x1 @x2))))
    :qid haseqTm_refine_fbb538fd82b0420825a0dac7871cdf04))
  :named haseqTm_refine_fbb538fd82b0420825a0dac7871cdf04))
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.UInt.uint_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos)
;     (a: FStar.UInt.uint_t n)
;     (b: FStar.UInt.uint_t n)
;     (_: Prims.squash (forall (i: Prims.nat{i < n}). FStar.UInt.nth a i = FStar.UInt.nth b i)).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Type0).
;             FStar.UInt.uint_t n == any_result ==> Prims.hasEq (FStar.UInt.uint_t n))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.nth_lemma’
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
   ;; def=FStar.UInt.fsti(273,0-275,23); use=FStar.UInt.fsti(273,0-275,23)
   (and
    ;; def=FStar.UInt.fsti(273,0-275,23); use=FStar.UInt.fsti(273,0-275,23)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.UInt.fsti(273,0-275,23); use=FStar.UInt.fsti(273,0-275,23)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(273,34-273,35)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(273,34-273,35)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(273,34-273,35)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.UInt.fsti(273,0-275,23); use=FStar.UInt.fsti(273,0-275,23)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.UInt.uint_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(273,48-273,49)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(273,48-273,49)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(273,48-273,49)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.UInt.fsti(273,0-275,23); use=FStar.UInt.fsti(273,0-275,23)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (Tm_refine_fbb538fd82b0420825a0dac7871cdf04 @x0 @x1 @x2)))
       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(275,17-275,22)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(275,17-275,22)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(273,34-273,35)
         (or
          label_3
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(275,17-275,22)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(275,17-275,22)
        (forall ((@x4 Term))
         (! (implies
           (and
            (HasType @x4 Prims.pos)
            ;; def=FStar.UInt.fsti(53,13-273,17); use=FStar.UInt.fsti(275,17-275,22)
            (= @x0 @x4))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(275,17-275,22)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 (Tm_type U_zero))
               ;; def=Prims.fst(556,34-556,40); use=FStar.UInt.fsti(275,17-275,20)
               (= (FStar.UInt.uint_t @x0) @x5))
              ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(275,17-275,18)
              (or
               label_4
               ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(275,17-275,18)
               (Valid
                ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(275,17-275,18)
                (Prims.hasEq U_zero (FStar.UInt.uint_t @x0)))))
             :qid @query.4)))
          :qid @query.3))))
      :qid @query.2))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.nth_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_Forall (Universe Term Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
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
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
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
(push) ;; push{1
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; _: i: nat{i < n} -> Prims.GTot prop
(declare-fun Tm_arrow_b26b7b54b84212981f66c8e8f2fda907 (Term) Term)
; kinding_Tm_arrow_b26b7b54b84212981f66c8e8f2fda907
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(153,16-153,30); use=FStar.UInt.fst(153,2-154,20)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_b26b7b54b84212981f66c8e8f2fda907 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_b26b7b54b84212981f66c8e8f2fda907 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_b26b7b54b84212981f66c8e8f2fda907))
  :named kinding_Tm_arrow_b26b7b54b84212981f66c8e8f2fda907))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(153,16-153,30); use=FStar.UInt.fst(153,2-154,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b26b7b54b84212981f66c8e8f2fda907 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_b26b7b54b84212981f66c8e8f2fda907 @x2)))
    :qid FStar.UInt_pre_typing_Tm_arrow_b26b7b54b84212981f66c8e8f2fda907))
  :named FStar.UInt_pre_typing_Tm_arrow_b26b7b54b84212981f66c8e8f2fda907))
; interpretation_Tm_arrow_b26b7b54b84212981f66c8e8f2fda907
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(153,16-153,30); use=FStar.UInt.fst(153,2-154,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b26b7b54b84212981f66c8e8f2fda907 @x1))
     (and
      ;; def=FStar.UInt.fst(153,16-153,30); use=FStar.UInt.fst(153,2-154,20)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x1))
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.UInt_interpretation_Tm_arrow_b26b7b54b84212981f66c8e8f2fda907.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b26b7b54b84212981f66c8e8f2fda907 @x1)))
    :qid FStar.UInt_interpretation_Tm_arrow_b26b7b54b84212981f66c8e8f2fda907))
  :named FStar.UInt_interpretation_Tm_arrow_b26b7b54b84212981f66c8e8f2fda907))






(declare-fun Tm_abs_50e0d16a94043f0582345c2fa4cd2bc6 (Term Term Term) Term)
; typing_Tm_abs_50e0d16a94043f0582345c2fa4cd2bc6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(153,8-153,78); use=FStar.UInt.fst(153,8-153,78)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_50e0d16a94043f0582345c2fa4cd2bc6 @x0 @x1 @x2)
     (Tm_arrow_b26b7b54b84212981f66c8e8f2fda907 @x0))
    :pattern ((Tm_abs_50e0d16a94043f0582345c2fa4cd2bc6 @x0 @x1 @x2))
    :qid typing_Tm_abs_50e0d16a94043f0582345c2fa4cd2bc6))
  :named typing_Tm_abs_50e0d16a94043f0582345c2fa4cd2bc6))
; interpretation_Tm_abs_50e0d16a94043f0582345c2fa4cd2bc6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(153,8-153,78); use=FStar.UInt.fst(153,8-153,78)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_50e0d16a94043f0582345c2fa4cd2bc6 @x1 @x2 @x3) @x0)
     (Prims.b2t
      (Prims.op_Equality
       Prims.bool
       (FStar.Seq.Base.index U_zero Prims.bool (FStar.UInt.to_vec @x1 @x2) @x0)
       (FStar.Seq.Base.index U_zero Prims.bool (FStar.UInt.to_vec @x1 @x3) @x0))))
    :pattern ((ApplyTT (Tm_abs_50e0d16a94043f0582345c2fa4cd2bc6 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_50e0d16a94043f0582345c2fa4cd2bc6))
  :named interpretation_Tm_abs_50e0d16a94043f0582345c2fa4cd2bc6))

; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(153,8-153,78); use=FStar.UInt.fst(153,8-153,78)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)
       (Tm_abs_50e0d16a94043f0582345c2fa4cd2bc6 @x0 @x1 @x2)))
     ;; def=FStar.UInt.fst(153,8-153,78); use=FStar.UInt.fst(153,8-153,78)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
        ;; def=FStar.UInt.fst(153,32-153,77); use=FStar.UInt.fst(153,32-153,77)
        (=
         (FStar.Seq.Base.index U_zero Prims.bool (FStar.UInt.to_vec @x0 @x1) @x3)
         (FStar.Seq.Base.index U_zero Prims.bool (FStar.UInt.to_vec @x0 @x2) @x3)))
       :qid l_quant_interp_f45c4cf82484188d0b8b8a3a09be78f8.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)
        (Tm_abs_50e0d16a94043f0582345c2fa4cd2bc6 @x0 @x1 @x2))))
    :qid l_quant_interp_f45c4cf82484188d0b8b8a3a09be78f8))
  :named l_quant_interp_f45c4cf82484188d0b8b8a3a09be78f8))





; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (i: Prims.nat{i < n}). FStar.UInt.nth a i = FStar.UInt.nth b i) /\
;     (forall (pure_result: Prims.unit). a = b ==> p pure_result) ==>
;     (forall (i: Prims.nat{i < n}).
;         (n > 0 ==> n >= 0) /\
;         (forall (any_result: Prims.pos).
;             n == any_result ==>
;             (forall (any_result: FStar.BitVector.bv_t n).
;                 FStar.UInt.to_vec a == any_result ==>
;                 (forall (return_val: FStar.BitVector.bv_t n).
;                     return_val == FStar.UInt.to_vec a ==>
;                     FStar.UInt.to_vec a == return_val ==>
;                     (i < n ==> i < FStar.Seq.Base.length (FStar.UInt.to_vec a)) /\
;                     (forall (any_result: i: Prims.nat{i < n}).
;                         i == any_result ==>
;                         (forall (any_result: Prims.bool).
;                             FStar.Seq.Base.index (FStar.UInt.to_vec a) i == any_result ==>
;                             (n > 0 ==> n >= 0) /\
;                             (forall (any_result: Prims.pos).
;                                 n == any_result ==>
;                                 (forall (any_result: FStar.BitVector.bv_t n).
;                                     FStar.UInt.to_vec b == any_result ==>
;                                     (forall (return_val: FStar.BitVector.bv_t n).
;                                         return_val == FStar.UInt.to_vec b ==>
;                                         FStar.UInt.to_vec b == return_val ==>
;                                         i < n ==> i < FStar.Seq.Base.length (FStar.UInt.to_vec b))))
;                         )))))) /\
;     (forall (any_result: (_: i: Prims.nat{i < n} -> Prims.GTot Prims.prop)).
;         (fun i ->
;             FStar.Seq.Base.index (FStar.UInt.to_vec a) i =
;             FStar.Seq.Base.index (FStar.UInt.to_vec b) i) ==
;         any_result ==>
;         (forall (any_result: Prims.prop).
;             (forall (i: Prims.nat{i < n}).
;                 FStar.Seq.Base.index (FStar.UInt.to_vec a) i =
;                 FStar.Seq.Base.index (FStar.UInt.to_vec b) i) ==
;             any_result ==>
;             (forall (i: Prims.nat{i < n}).
;                 FStar.Seq.Base.index (FStar.UInt.to_vec a) i =
;                 FStar.Seq.Base.index (FStar.UInt.to_vec b) i) /\
;             (forall (pure_result: Prims.unit).
;                 (forall (i: Prims.nat{i < n}).
;                     FStar.Seq.Base.index (FStar.UInt.to_vec a) i =
;                     FStar.Seq.Base.index (FStar.UInt.to_vec b) i) ==>
;                 (n > 0 ==> n >= 0) /\
;                 (forall (any_result: Prims.pos).
;                     n == any_result ==>
;                     FStar.Seq.Base.equal (FStar.UInt.to_vec a) (FStar.UInt.to_vec b) /\
;                     (forall (pure_result: Prims.unit). a = b ==> p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let nth_lemma’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.UInt.fsti(274,18-274,58); use=FStar.UInt.fst(153,2-154,20)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
             ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fst(153,2-154,20)
             (= (FStar.UInt.nth @x0 @x1 @x4) (FStar.UInt.nth @x0 @x2 @x4)))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(153,2-154,20)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.UInt.fsti(275,17-275,22); use=FStar.UInt.fst(153,2-154,20)
              (or
               label_2
               ;; def=FStar.UInt.fsti(275,17-275,22); use=FStar.UInt.fst(153,2-154,20)
               (= @x1 @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(153,2-154,20)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(153,2-154,20)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(153,2-154,20)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(153,2-154,20)
               (ApplyTT @x3 @x4)))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(153,2-154,20)
         (and
          ;; def=FStar.UInt.fst(153,2-154,20); use=FStar.UInt.fst(153,2-154,20)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(153,8-153,78)
             (and
              (implies
               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(153,47-153,48)
               (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(153,47-153,48)
               (or
                label_3
                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(153,47-153,48)
                (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(153,8-153,78)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.pos)
                  ;; def=FStar.UInt.fsti(181,17-181,18); use=FStar.UInt.fst(153,8-153,78)
                  (= @x0 @x5))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(153,8-153,78)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 (FStar.BitVector.bv_t @x0))
                     ;; def=FStar.UInt.fsti(181,45-181,53); use=FStar.UInt.fst(153,38-153,51)
                     (= (FStar.UInt.to_vec @x0 @x1) @x6))
                    ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(153,8-153,78)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 (FStar.BitVector.bv_t @x0))
                        ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(153,8-153,78)
                        (= @x7 (FStar.UInt.to_vec @x0 @x1))
                        ;; def=FStar.Seq.Base.fsti(32,23-32,24); use=FStar.UInt.fst(153,8-153,78)
                        (= (FStar.UInt.to_vec @x0 @x1) @x7))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(153,8-153,78)
                       (and
                        (implies
                         ;; def=FStar.UInt.fst(153,23-153,28); use=FStar.UInt.fst(153,52-153,53)
                         (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x0))
                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(153,52-153,53)
                         (or
                          label_4
                          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(153,52-153,53)
                          (<
                           (BoxInt_proj_0 @x4)
                           (BoxInt_proj_0
                            (FStar.Seq.Base.length U_zero Prims.bool (FStar.UInt.to_vec @x0 @x1))))))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(153,8-153,78)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
                            ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.UInt.fst(153,8-153,78)
                            (= @x4 @x8))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(153,8-153,78)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 Prims.bool)
                               ;; def=FStar.UInt.fst(153,8-153,78); use=FStar.UInt.fst(153,8-153,78)
                               (=
                                (FStar.Seq.Base.index
                                 U_zero
                                 Prims.bool
                                 (FStar.UInt.to_vec @x0 @x1)
                                 @x4)
                                @x9))
                              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(153,8-153,78)
                              (and
                               (implies
                                ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(153,71-153,72)
                                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(153,71-153,72)
                                (or
                                 label_5
                                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(153,71-153,72)
                                 (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(153,8-153,78)
                               (forall ((@x10 Term))
                                (! (implies
                                  (and
                                   (HasType @x10 Prims.pos)
                                   ;; def=FStar.UInt.fsti(181,17-181,18); use=FStar.UInt.fst(153,8-153,78)
                                   (= @x0 @x10))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(153,8-153,78)
                                  (forall ((@x11 Term))
                                   (! (implies
                                     (and
                                      (HasType @x11 (FStar.BitVector.bv_t @x0))
                                      ;; def=FStar.UInt.fsti(181,45-181,53); use=FStar.UInt.fst(153,62-153,75)
                                      (= (FStar.UInt.to_vec @x0 @x2) @x11))
                                     ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(153,8-153,78)
                                     (forall ((@x12 Term))
                                      (! (implies
                                        (and
                                         (HasType @x12 (FStar.BitVector.bv_t @x0))
                                         ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(153,8-153,78)
                                         (= @x12 (FStar.UInt.to_vec @x0 @x2))
                                         ;; def=FStar.Seq.Base.fsti(32,23-32,24); use=FStar.UInt.fst(153,8-153,78)
                                         (= (FStar.UInt.to_vec @x0 @x2) @x12)
                                         ;; def=FStar.UInt.fst(153,23-153,28); use=FStar.UInt.fst(153,76-153,77)
                                         (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x0)))
                                        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(153,76-153,77)
                                        (or
                                         label_6
                                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(153,76-153,77)
                                         (<
                                          (BoxInt_proj_0 @x4)
                                          (BoxInt_proj_0
                                           (FStar.Seq.Base.length
                                            U_zero
                                            Prims.bool
                                            (FStar.UInt.to_vec @x0 @x2))))))
                                       :qid @query.12)))
                                    :qid @query.11)))
                                 :qid @query.10))))
                             :qid @query.9)))
                          :qid @query.8))))
                      :qid @query.7)))
                   :qid @query.6)))
                :qid @query.5))))
            :qid @query.4))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(153,2-154,20)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (Tm_arrow_b26b7b54b84212981f66c8e8f2fda907 @x0))
              ;; def=Prims.fst(264,55-264,56); use=FStar.UInt.fst(153,2-154,20)
              (= (Tm_abs_50e0d16a94043f0582345c2fa4cd2bc6 @x0 @x1 @x2) @x4))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(153,2-154,20)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.prop)
                 ;; def=Prims.fst(620,13-620,14); use=FStar.UInt.fst(153,2-154,20)
                 (=
                  (Prims.l_Forall
                   U_zero
                   (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)
                   (Tm_abs_50e0d16a94043f0582345c2fa4cd2bc6 @x0 @x1 @x2))
                  @x5))
                ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(153,2-153,8)
                (and
                 ;; def=FStar.UInt.fst(153,8-153,78); use=FStar.UInt.fst(153,2-153,8)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
                    ;; def=FStar.UInt.fst(153,32-153,77); use=FStar.UInt.fst(153,2-153,8)
                    (or
                     label_7
                     ;; def=FStar.UInt.fst(153,32-153,77); use=FStar.UInt.fst(153,2-153,8)
                     (=
                      (FStar.Seq.Base.index U_zero Prims.bool (FStar.UInt.to_vec @x0 @x1) @x6)
                      (FStar.Seq.Base.index U_zero Prims.bool (FStar.UInt.to_vec @x0 @x2) @x6))))
                   :qid @query.15))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(153,2-153,8)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.unit)
                     ;; def=FStar.UInt.fst(153,8-153,78); use=FStar.UInt.fst(153,2-153,8)
                     (forall ((@x7 Term))
                      (! (implies
                        (HasType @x7 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
                        ;; def=FStar.UInt.fst(153,32-153,77); use=FStar.UInt.fst(153,2-153,8)
                        (=
                         (FStar.Seq.Base.index U_zero Prims.bool (FStar.UInt.to_vec @x0 @x1) @x7)
                         (FStar.Seq.Base.index U_zero Prims.bool (FStar.UInt.to_vec @x0 @x2) @x7)))
                       :qid @query.17)))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(153,2-154,20)
                    (and
                     (implies
                      ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(153,2-154,20)
                      (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(152,15-152,16)
                      (or
                       label_8
                       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(153,2-154,20)
                       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(153,2-154,20)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 Prims.pos)
                         ;; def=FStar.UInt.fsti(192,21-192,22); use=FStar.UInt.fst(153,2-154,20)
                         (= @x0 @x7))
                        ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(154,2-154,16)
                        (and
                         ;; def=FStar.UInt.fsti(193,18-193,45); use=FStar.UInt.fst(154,2-154,16)
                         (or
                          label_9
                          ;; def=FStar.UInt.fsti(193,18-193,45); use=FStar.UInt.fst(154,2-154,16)
                          (Valid
                           ;; def=FStar.UInt.fsti(193,18-193,45); use=FStar.UInt.fst(154,2-154,16)
                           (FStar.Seq.Base.equal
                            U_zero
                            Prims.bool
                            (FStar.UInt.to_vec @x0 @x1)
                            (FStar.UInt.to_vec @x0 @x2))))
                         ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(154,2-154,16)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType @x8 Prims.unit)
                             ;; def=FStar.UInt.fsti(193,56-193,61); use=FStar.UInt.fst(154,2-154,16)
                             (= @x1 @x2))
                            ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(154,2-154,16)
                            (Valid
                             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(154,2-154,16)
                             (ApplyTT @x3 @x8)))
                           :qid @query.19))))
                       :qid @query.18))))
                   :qid @query.16))))
               :qid @query.14)))
            :qid @query.13))))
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

; QUERY ID: (FStar.UInt.nth_lemma, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let nth_lemma’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(153,2-154,20)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(152,15-152,16)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(153,2-154,20)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(153,2-154,20)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(152,15-152,16)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(153,2-154,20)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.nth_lemma, 3)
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
 (! ;; def=FStar.UInt.fsti(279,18-279,22); use=FStar.UInt.fsti(279,2-279,7)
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
; Encoding query formula : forall (n: Prims.pos) (i: Prims.nat{i < n}) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) n > 0 ==> n >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.zero_nth_lemma’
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
   ;; def=FStar.UInt.fsti(278,0-280,33); use=FStar.UInt.fsti(278,0-280,33)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.pos)
       (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
       (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
       ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(279,43-279,44)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(279,43-279,44)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(279,43-279,44)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt.zero_nth_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.zero_vec (Term) Term)
(declare-fun FStar.UInt.zero (Term) Term)
; Equation for FStar.BitVector.zero_vec
;;; Fact-ids: Name FStar.BitVector.zero_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(36,4-36,12); use=FStar.BitVector.fsti(36,4-36,12)
  (forall ((@x0 Term))
   (! (=
     (FStar.BitVector.zero_vec @x0)
     (FStar.Seq.Base.create U_zero Prims.bool @x0 (BoxBool false)))
    :pattern ((FStar.BitVector.zero_vec @x0))
    :qid equation_FStar.BitVector.zero_vec))
  :named equation_FStar.BitVector.zero_vec))
; Equation for FStar.UInt.zero
;;; Fact-ids: Name FStar.UInt.zero; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(57,4-57,8); use=FStar.UInt.fsti(57,4-57,8)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.zero @x0) (BoxInt 0))
    :pattern ((FStar.UInt.zero @x0))
    :qid equation_FStar.UInt.zero))
  :named equation_FStar.UInt.zero))
; Lemma: FStar.UInt.zero_to_vec_lemma
;;; Fact-ids: Name FStar.UInt.zero_to_vec_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.UInt.fsti(238,33-238,82); use=FStar.UInt.fst(127,8-127,25)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 (FStar.UInt.zero @x0))
       @x1)
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.zero_vec @x0) @x1)))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 (FStar.UInt.zero @x0))
       @x1))
    :qid lemma_FStar.UInt.zero_to_vec_lemma))
  :named lemma_FStar.UInt.zero_to_vec_lemma))
; free var typing
;;; Fact-ids: Name FStar.BitVector.zero_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(36,4-36,12); use=FStar.BitVector.fsti(36,4-36,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.pos)
     (HasType (FStar.BitVector.zero_vec @x0) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.zero_vec @x0))
    :qid typing_FStar.BitVector.zero_vec))
  :named typing_FStar.BitVector.zero_vec))
; free var typing
;;; Fact-ids: Name FStar.UInt.zero; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(57,4-57,8); use=FStar.UInt.fsti(57,4-57,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.zero @x0) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.zero @x0))
    :qid typing_FStar.UInt.zero))
  :named typing_FStar.UInt.zero))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (i: Prims.nat{i < n}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt.nth (FStar.UInt.zero n) i = false ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let zero_nth_lemma’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(156,26-156,28)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.UInt.fsti(279,33-279,55); use=FStar.UInt.fst(156,26-156,28)
              (or
               label_2
               ;; def=FStar.UInt.fsti(279,33-279,55); use=FStar.UInt.fst(156,26-156,28)
               (= (FStar.UInt.nth @x0 (FStar.UInt.zero @x0) @x1) (BoxBool false))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(156,26-156,28)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(156,26-156,28)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(156,26-156,28)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(156,26-156,28)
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

; QUERY ID: (FStar.UInt.zero_nth_lemma, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (n: Prims.pos) (p: Prims.nat{p < n}) (i: Prims.nat{i < n}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (i = n - p - 1 ==> FStar.UInt.nth (FStar.UInt.pow2_n p) i = true) /\
;         (i <> n - p - 1 ==> FStar.UInt.nth (FStar.UInt.pow2_n p) i = false) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pow2_nth_lemma’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
       (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(158,28-158,30)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              (implies
               ;; def=FStar.UInt.fsti(284,18-284,31); use=FStar.UInt.fst(158,28-158,30)
               (= @x2 (Prims.op_Subtraction (Prims.op_Subtraction @x0 @x1) (BoxInt 1)))
               ;; def=FStar.UInt.fsti(284,36-284,62); use=FStar.UInt.fst(158,28-158,30)
               (or
                label_2
                ;; def=FStar.UInt.fsti(284,36-284,62); use=FStar.UInt.fst(158,28-158,30)
                (= (FStar.UInt.nth @x0 (FStar.UInt.pow2_n @x0 @x1) @x2) (BoxBool true))))
              (implies
               ;; def=FStar.UInt.fsti(285,18-285,32); use=FStar.UInt.fst(158,28-158,30)
               (not (= @x2 (Prims.op_Subtraction (Prims.op_Subtraction @x0 @x1) (BoxInt 1))))
               ;; def=FStar.UInt.fsti(285,37-285,64); use=FStar.UInt.fst(158,28-158,30)
               (or
                label_3
                ;; def=FStar.UInt.fsti(285,37-285,64); use=FStar.UInt.fst(158,28-158,30)
                (= (FStar.UInt.nth @x0 (FStar.UInt.pow2_n @x0 @x1) @x2) (BoxBool false)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(158,28-158,30)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(158,28-158,30)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(158,28-158,30)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(158,28-158,30)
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.pow2_nth_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (i: Prims.nat{i < n}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (i = n - 1 ==> FStar.UInt.nth (FStar.UInt.one n) i = true) /\
;         (i < n - 1 ==> FStar.UInt.nth (FStar.UInt.one n) i = false) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let one_nth_lemma’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(160,25-160,27)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              (implies
               ;; def=FStar.UInt.fsti(290,18-290,27); use=FStar.UInt.fst(160,25-160,27)
               (= @x1 (Prims.op_Subtraction @x0 (BoxInt 1)))
               ;; def=FStar.UInt.fsti(290,32-290,52); use=FStar.UInt.fst(160,25-160,27)
               (or
                label_2
                ;; def=FStar.UInt.fsti(290,32-290,52); use=FStar.UInt.fst(160,25-160,27)
                (= (FStar.UInt.nth @x0 (FStar.UInt.one @x0) @x1) (BoxBool true))))
              (implies
               ;; def=FStar.UInt.fsti(291,18-291,27); use=FStar.UInt.fst(160,25-160,27)
               (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.op_Subtraction @x0 (BoxInt 1))))
               ;; def=FStar.UInt.fsti(291,32-291,53); use=FStar.UInt.fst(160,25-160,27)
               (or
                label_3
                ;; def=FStar.UInt.fsti(291,32-291,53); use=FStar.UInt.fst(160,25-160,27)
                (= (FStar.UInt.nth @x0 (FStar.UInt.one @x0) @x1) (BoxBool false)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(160,25-160,27)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(160,25-160,27)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(160,25-160,27)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(160,25-160,27)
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.one_nth_lemma, 1)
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
 (! ;; def=FStar.UInt.fsti(295,18-295,22); use=FStar.UInt.fsti(295,2-295,7)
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
; Encoding query formula : forall (n: Prims.pos) (i: Prims.nat{i < n}) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) n > 0 ==> n >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.ones_nth_lemma’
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
   ;; def=FStar.UInt.fsti(294,0-296,33); use=FStar.UInt.fsti(294,0-296,33)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.pos)
       (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
       (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
       ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(295,44-295,45)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(295,44-295,45)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(295,44-295,45)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt.ones_nth_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (i: Prims.nat{i < n}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.UInt.nth (FStar.UInt.ones n) i = true ==> p pure_result
;     ) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ones_nth_lemma’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(162,26-162,28)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.UInt.fsti(295,33-295,56); use=FStar.UInt.fst(162,26-162,28)
              (or
               label_2
               ;; def=FStar.UInt.fsti(295,33-295,56); use=FStar.UInt.fst(162,26-162,28)
               (= (FStar.UInt.nth @x0 (FStar.UInt.ones @x0) @x1) (BoxBool true))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(162,26-162,28)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(162,26-162,28)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(162,26-162,28)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(162,26-162,28)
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

; QUERY ID: (FStar.UInt.ones_nth_lemma, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (n > 0 ==> n >= 0) /\
;   (n > 0 ==> n >= 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (n > 0 ==> n >= 0) /\
;       (forall (any_result: Prims.pos).
;           n == any_result ==>
;           (forall (any_result: FStar.BitVector.bv_t n).
;               FStar.UInt.to_vec a == any_result ==> n > 0 ==> n >= 0)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logand’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(299,60-300,57)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(300,2-300,57)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(299,60-299,61)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(300,2-300,57)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(300,12-300,13)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(300,12-300,13)
        (or
         label_2
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(300,12-300,13)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(300,2-300,57)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.pos)
           ;; def=FStar.UInt.fsti(185,19-299,14); use=FStar.UInt.fsti(300,2-300,57)
           (= @x0 @x3))
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(300,2-300,57)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(300,38-300,39)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(300,38-300,39)
            (or
             label_3
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(300,38-300,39)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(300,2-300,57)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.pos)
               ;; def=FStar.UInt.fsti(181,17-299,14); use=FStar.UInt.fsti(300,2-300,57)
               (= @x0 @x4))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(300,2-300,57)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 (FStar.BitVector.bv_t @x0))
                  ;; def=FStar.BitVector.fsti(45,30-45,31); use=FStar.UInt.fsti(300,2-300,57)
                  (= (FStar.UInt.to_vec @x0 @x1) @x5)
                  ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(300,52-300,53)
                  (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(300,52-300,53)
                 (or
                  label_4
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(300,52-300,53)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.3)))
             :qid @query.2))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logand, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let logand’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(300,2-300,57)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(299,30-299,31)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(300,2-300,57)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(300,2-300,57)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(299,43-299,44)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(300,2-300,57)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logand, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (n > 0 ==> n >= 0) /\
;   (n > 0 ==> n >= 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (n > 0 ==> n >= 0) /\
;       (forall (any_result: Prims.pos).
;           n == any_result ==>
;           (forall (any_result: FStar.BitVector.bv_t n).
;               FStar.UInt.to_vec a == any_result ==> n > 0 ==> n >= 0)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logxor’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(302,60-303,57)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(303,2-303,57)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(302,60-302,61)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(303,2-303,57)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(303,12-303,13)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(303,12-303,13)
        (or
         label_2
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(303,12-303,13)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(303,2-303,57)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.pos)
           ;; def=FStar.UInt.fsti(185,19-302,14); use=FStar.UInt.fsti(303,2-303,57)
           (= @x0 @x3))
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(303,2-303,57)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(303,38-303,39)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(303,38-303,39)
            (or
             label_3
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(303,38-303,39)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(303,2-303,57)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.pos)
               ;; def=FStar.UInt.fsti(181,17-302,14); use=FStar.UInt.fsti(303,2-303,57)
               (= @x0 @x4))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(303,2-303,57)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 (FStar.BitVector.bv_t @x0))
                  ;; def=FStar.BitVector.fsti(56,30-56,31); use=FStar.UInt.fsti(303,2-303,57)
                  (= (FStar.UInt.to_vec @x0 @x1) @x5)
                  ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(303,52-303,53)
                  (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(303,52-303,53)
                 (or
                  label_4
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(303,52-303,53)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.3)))
             :qid @query.2))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logxor, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let logxor’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(303,2-303,57)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(302,30-302,31)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(303,2-303,57)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(303,2-303,57)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(302,43-302,44)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(303,2-303,57)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logxor, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (n > 0 ==> n >= 0) /\
;   (n > 0 ==> n >= 0) /\
;   (forall (any_result: Prims.pos).
;       n == any_result ==>
;       (n > 0 ==> n >= 0) /\
;       (forall (any_result: Prims.pos).
;           n == any_result ==>
;           (forall (any_result: FStar.BitVector.bv_t n).
;               FStar.UInt.to_vec a == any_result ==> n > 0 ==> n >= 0)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logor’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(305,59-306,56)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(306,2-306,56)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(305,59-305,60)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(306,2-306,56)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(306,12-306,13)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(306,12-306,13)
        (or
         label_2
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(306,12-306,13)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(306,2-306,56)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.pos)
           ;; def=FStar.UInt.fsti(185,19-305,13); use=FStar.UInt.fsti(306,2-306,56)
           (= @x0 @x3))
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(306,2-306,56)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(306,37-306,38)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(306,37-306,38)
            (or
             label_3
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(306,37-306,38)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(306,2-306,56)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.pos)
               ;; def=FStar.UInt.fsti(181,17-305,13); use=FStar.UInt.fsti(306,2-306,56)
               (= @x0 @x4))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(306,2-306,56)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 (FStar.BitVector.bv_t @x0))
                  ;; def=FStar.BitVector.fsti(67,29-67,30); use=FStar.UInt.fsti(306,2-306,56)
                  (= (FStar.UInt.to_vec @x0 @x1) @x5)
                  ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(306,51-306,52)
                  (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(306,51-306,52)
                 (or
                  label_4
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(306,51-306,52)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.3)))
             :qid @query.2))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logor, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let logor’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(306,2-306,56)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(305,29-305,30)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(306,2-306,56)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(306,2-306,56)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(305,42-305,43)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(306,2-306,56)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logor, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n).
;   (n > 0 ==> n >= 0) /\
;   (n > 0 ==> n >= 0) /\ (forall (any_result: Prims.pos). n == any_result ==> n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lognot’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(308,47-309,43)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(309,2-309,43)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(308,47-308,48)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(309,2-309,43)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(309,12-309,13)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(309,12-309,13)
        (or
         label_2
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(309,12-309,13)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(309,2-309,43)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Prims.pos)
           ;; def=FStar.UInt.fsti(185,19-308,14); use=FStar.UInt.fsti(309,2-309,43)
           (= @x0 @x2)
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(309,38-309,39)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(309,38-309,39)
          (or
           label_3
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(309,38-309,39)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt.lognot, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let lognot’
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
       (HasType @x0 Prims.pos)
       ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(309,2-309,43)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(308,30-308,31)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(309,2-309,43)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt.lognot, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.logand_definition’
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
   ;; def=FStar.UInt.fsti(312,0-315,37); use=FStar.UInt.fsti(312,0-315,37)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Prims.pos)
      ;; def=FStar.UInt.fsti(312,0-315,37); use=FStar.UInt.fsti(312,0-315,37)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(312,42-312,43)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(312,42-312,43)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(312,42-312,43)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=FStar.UInt.fsti(312,0-315,37); use=FStar.UInt.fsti(312,0-315,37)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(312,56-312,57)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(312,56-312,57)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(312,56-312,57)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logand_definition, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.logand_vec (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.BitVector.logand_vec.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.UInt.logand (Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.BitVector.logand_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(45,8-45,18); use=FStar.BitVector.fsti(45,8-45,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.logand_vec @x0 @x1 @x2)
     (FStar.BitVector.logand_vec.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.BitVector.logand_vec @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.BitVector.logand_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.BitVector.logand_vec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.BitVector.logand_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(45,8-45,18); use=FStar.BitVector.fsti(45,8-45,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.BitVector.logand_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.BitVector.logand_vec.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.BitVector.logand_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.BitVector.logand_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.BitVector.logand_vec.fuel_instrumented))
; Equation for FStar.UInt.logand
;;; Fact-ids: Name FStar.UInt.logand; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(299,4-299,10); use=FStar.UInt.fsti(299,4-299,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.logand @x0 @x1 @x2)
     (FStar.UInt.from_vec
      @x0
      (FStar.BitVector.logand_vec @x0 (FStar.UInt.to_vec @x0 @x1) (FStar.UInt.to_vec @x0 @x2))))
    :pattern ((FStar.UInt.logand @x0 @x1 @x2))
    :qid equation_FStar.UInt.logand))
  :named equation_FStar.UInt.logand))
; Equation for fuel-instrumented recursive function: FStar.BitVector.logand_vec
;;; Fact-ids: Name FStar.BitVector.logand_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(45,8-45,18); use=FStar.BitVector.fsti(45,8-45,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.BitVector.bv_t @x1))
      (HasType @x3 (FStar.BitVector.bv_t @x1)))
     (=
      (FStar.BitVector.logand_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 (Prims.op_Equality Prims.int @x1 (BoxInt 1))))
       (ite
        (= @lb4 (BoxBool true))
        (FStar.Seq.Base.create
         U_zero
         Prims.bool
         (BoxInt 1)
         (Prims.op_AmpAmp
          (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))
          (FStar.Seq.Base.index U_zero Prims.bool @x3 (BoxInt 0))))
        (FStar.Seq.Base.append
         U_zero
         Prims.bool
         (FStar.Seq.Base.create
          U_zero
          Prims.bool
          (BoxInt 1)
          (Prims.op_AmpAmp
           (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))
           (FStar.Seq.Base.index U_zero Prims.bool @x3 (BoxInt 0))))
         (FStar.BitVector.logand_vec.fuel_instrumented
          @u0
          (Prims.op_Subtraction @x1 (BoxInt 1))
          (FStar.Seq.Base.slice U_zero Prims.bool @x2 (BoxInt 1) @x1)
          (FStar.Seq.Base.slice U_zero Prims.bool @x3 (BoxInt 1) @x1)))))))
    :weight 0
    :pattern ((FStar.BitVector.logand_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.BitVector.logand_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.BitVector.logand_vec.fuel_instrumented))
; Lemma: FStar.BitVector.logand_vec_definition
;;; Fact-ids: Name FStar.BitVector.logand_vec_definition; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (FStar.BitVector.bv_t @x0))
      (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.BitVector.fsti(52,21-52,75); use=FStar.BitVector.fsti(52,21-52,75)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.logand_vec.fuel_instrumented ZFuel @x0 @x1 @x2)
       @x3)
      (Prims.op_AmpAmp
       (FStar.Seq.Base.index U_zero Prims.bool @x1 @x3)
       (FStar.Seq.Base.index U_zero Prims.bool @x2 @x3))))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.logand_vec.fuel_instrumented ZFuel @x0 @x1 @x2)
       @x3))
    :qid lemma_FStar.BitVector.logand_vec_definition))
  :named lemma_FStar.BitVector.logand_vec_definition))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.BitVector.logand_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(45,8-45,18); use=FStar.BitVector.fsti(45,8-45,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.BitVector.bv_t @x1))
      (HasType @x3 (FStar.BitVector.bv_t @x1)))
     (HasType
      (FStar.BitVector.logand_vec.fuel_instrumented @u0 @x1 @x2 @x3)
      (FStar.BitVector.bv_t @x1)))
    :pattern ((FStar.BitVector.logand_vec.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.BitVector.logand_vec.fuel_instrumented))
  :named token_correspondence_FStar.BitVector.logand_vec.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.BitVector.logand_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(45,8-45,18); use=FStar.BitVector.fsti(45,8-45,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (FStar.BitVector.bv_t @x0)))
     (HasType (FStar.BitVector.logand_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.logand_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.logand_vec))
  :named typing_FStar.BitVector.logand_vec))
; free var typing
;;; Fact-ids: Name FStar.UInt.logand; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(299,4-299,10); use=FStar.UInt.fsti(299,4-299,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.logand @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.logand @x0 @x1 @x2))
    :qid typing_FStar.UInt.logand))
  :named typing_FStar.UInt.logand))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n) (i: Prims.nat{i < n}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt.nth (FStar.UInt.logand a b) i = (FStar.UInt.nth a i && FStar.UInt.nth b i) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logand_definition’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(164,33-164,35)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.UInt.fsti(314,17-314,60); use=FStar.UInt.fst(164,33-164,35)
              (or
               label_2
               ;; def=FStar.UInt.fsti(314,17-314,60); use=FStar.UInt.fst(164,33-164,35)
               (=
                (FStar.UInt.nth @x0 (FStar.UInt.logand @x0 @x1 @x2) @x3)
                (Prims.op_AmpAmp (FStar.UInt.nth @x0 @x1 @x3) (FStar.UInt.nth @x0 @x2 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(164,33-164,35)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(164,33-164,35)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(164,33-164,35)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(164,33-164,35)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x4 @x5)))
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

; QUERY ID: (FStar.UInt.logand_definition, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let logand_definition’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(164,33-164,35)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(164,23-164,24)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(164,33-164,35)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(164,33-164,35)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(164,23-164,24)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(164,33-164,35)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logand_definition, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.logxor_definition’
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
   ;; def=FStar.UInt.fsti(317,0-320,37); use=FStar.UInt.fsti(317,0-320,37)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Prims.pos)
      ;; def=FStar.UInt.fsti(317,0-320,37); use=FStar.UInt.fsti(317,0-320,37)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(317,42-317,43)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(317,42-317,43)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(317,42-317,43)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=FStar.UInt.fsti(317,0-320,37); use=FStar.UInt.fsti(317,0-320,37)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(317,56-317,57)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(317,56-317,57)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(317,56-317,57)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logxor_definition, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.logxor_vec (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.BitVector.logxor_vec.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.UInt.logxor (Term Term Term) Term)
(declare-fun Prims.op_disEquality (Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.BitVector.logxor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(56,8-56,18); use=FStar.BitVector.fsti(56,8-56,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.logxor_vec @x0 @x1 @x2)
     (FStar.BitVector.logxor_vec.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.BitVector.logxor_vec @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.BitVector.logxor_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.BitVector.logxor_vec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.BitVector.logxor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(56,8-56,18); use=FStar.BitVector.fsti(56,8-56,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.BitVector.logxor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.BitVector.logxor_vec.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.BitVector.logxor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.BitVector.logxor_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.BitVector.logxor_vec.fuel_instrumented))
; Equation for FStar.UInt.logxor
;;; Fact-ids: Name FStar.UInt.logxor; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(302,4-302,10); use=FStar.UInt.fsti(302,4-302,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.logxor @x0 @x1 @x2)
     (FStar.UInt.from_vec
      @x0
      (FStar.BitVector.logxor_vec @x0 (FStar.UInt.to_vec @x0 @x1) (FStar.UInt.to_vec @x0 @x2))))
    :pattern ((FStar.UInt.logxor @x0 @x1 @x2))
    :qid equation_FStar.UInt.logxor))
  :named equation_FStar.UInt.logxor))
; Equation for fuel-instrumented recursive function: FStar.BitVector.logxor_vec
;;; Fact-ids: Name FStar.BitVector.logxor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(56,8-56,18); use=FStar.BitVector.fsti(56,8-56,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.BitVector.bv_t @x1))
      (HasType @x3 (FStar.BitVector.bv_t @x1)))
     (=
      (FStar.BitVector.logxor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 (Prims.op_Equality Prims.int @x1 (BoxInt 1))))
       (ite
        (= @lb4 (BoxBool true))
        (FStar.Seq.Base.create
         U_zero
         Prims.bool
         (BoxInt 1)
         (Prims.op_disEquality
          Prims.bool
          (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))
          (FStar.Seq.Base.index U_zero Prims.bool @x3 (BoxInt 0))))
        (FStar.Seq.Base.append
         U_zero
         Prims.bool
         (FStar.Seq.Base.create
          U_zero
          Prims.bool
          (BoxInt 1)
          (Prims.op_disEquality
           Prims.bool
           (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))
           (FStar.Seq.Base.index U_zero Prims.bool @x3 (BoxInt 0))))
         (FStar.BitVector.logxor_vec.fuel_instrumented
          @u0
          (Prims.op_Subtraction @x1 (BoxInt 1))
          (FStar.Seq.Base.slice U_zero Prims.bool @x2 (BoxInt 1) @x1)
          (FStar.Seq.Base.slice U_zero Prims.bool @x3 (BoxInt 1) @x1)))))))
    :weight 0
    :pattern ((FStar.BitVector.logxor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.BitVector.logxor_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.BitVector.logxor_vec.fuel_instrumented))
; Lemma: FStar.BitVector.logxor_vec_definition
;;; Fact-ids: Name FStar.BitVector.logxor_vec_definition; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (FStar.BitVector.bv_t @x0))
      (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.BitVector.fsti(63,21-63,75); use=FStar.BitVector.fsti(63,21-63,75)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.logxor_vec.fuel_instrumented ZFuel @x0 @x1 @x2)
       @x3)
      (Prims.op_disEquality
       Prims.bool
       (FStar.Seq.Base.index U_zero Prims.bool @x1 @x3)
       (FStar.Seq.Base.index U_zero Prims.bool @x2 @x3))))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.logxor_vec.fuel_instrumented ZFuel @x0 @x1 @x2)
       @x3))
    :qid lemma_FStar.BitVector.logxor_vec_definition))
  :named lemma_FStar.BitVector.logxor_vec_definition))
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_disEquality @x0 @x1 @x2) (BoxBool (not (= @x1 @x2))))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid primitive_Prims.op_disEquality))
  :named primitive_Prims.op_disEquality))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.BitVector.logxor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(56,8-56,18); use=FStar.BitVector.fsti(56,8-56,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.BitVector.bv_t @x1))
      (HasType @x3 (FStar.BitVector.bv_t @x1)))
     (HasType
      (FStar.BitVector.logxor_vec.fuel_instrumented @u0 @x1 @x2 @x3)
      (FStar.BitVector.bv_t @x1)))
    :pattern ((FStar.BitVector.logxor_vec.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.BitVector.logxor_vec.fuel_instrumented))
  :named token_correspondence_FStar.BitVector.logxor_vec.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.BitVector.logxor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(56,8-56,18); use=FStar.BitVector.fsti(56,8-56,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (FStar.BitVector.bv_t @x0)))
     (HasType (FStar.BitVector.logxor_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.logxor_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.logxor_vec))
  :named typing_FStar.BitVector.logxor_vec))
; free var typing
;;; Fact-ids: Name FStar.UInt.logxor; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(302,4-302,10); use=FStar.UInt.fsti(302,4-302,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.logxor @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.logxor @x0 @x1 @x2))
    :qid typing_FStar.UInt.logxor))
  :named typing_FStar.UInt.logxor))
; free var typing
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 @x0))
     (HasType (Prims.op_disEquality @x0 @x1 @x2) Prims.bool))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid typing_Prims.op_disEquality))
  :named typing_Prims.op_disEquality))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n) (i: Prims.nat{i < n}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt.nth (FStar.UInt.logxor a b) i = (FStar.UInt.nth a i <> FStar.UInt.nth b i) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logxor_definition’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(166,33-166,35)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.UInt.fsti(319,17-319,60); use=FStar.UInt.fst(166,33-166,35)
              (or
               label_2
               ;; def=FStar.UInt.fsti(319,17-319,60); use=FStar.UInt.fst(166,33-166,35)
               (=
                (FStar.UInt.nth @x0 (FStar.UInt.logxor @x0 @x1 @x2) @x3)
                (Prims.op_disEquality
                 Prims.bool
                 (FStar.UInt.nth @x0 @x1 @x3)
                 (FStar.UInt.nth @x0 @x2 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(166,33-166,35)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(166,33-166,35)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(166,33-166,35)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(166,33-166,35)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x4 @x5)))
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

; QUERY ID: (FStar.UInt.logxor_definition, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let logxor_definition’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(166,33-166,35)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(166,23-166,24)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(166,33-166,35)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(166,33-166,35)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(166,23-166,24)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(166,33-166,35)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logxor_definition, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.logor_definition’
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
   ;; def=FStar.UInt.fsti(322,0-325,36); use=FStar.UInt.fsti(322,0-325,36)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Prims.pos)
      ;; def=FStar.UInt.fsti(322,0-325,36); use=FStar.UInt.fsti(322,0-325,36)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(322,41-322,42)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(322,41-322,42)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(322,41-322,42)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=FStar.UInt.fsti(322,0-325,36); use=FStar.UInt.fsti(322,0-325,36)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(322,55-322,56)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(322,55-322,56)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(322,55-322,56)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logor_definition, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.logor_vec (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.BitVector.logor_vec.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.UInt.logor (Term Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.BitVector.logor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(67,8-67,17); use=FStar.BitVector.fsti(67,8-67,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.logor_vec @x0 @x1 @x2)
     (FStar.BitVector.logor_vec.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.BitVector.logor_vec @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.BitVector.logor_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.BitVector.logor_vec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.BitVector.logor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(67,8-67,17); use=FStar.BitVector.fsti(67,8-67,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.BitVector.logor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.BitVector.logor_vec.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.BitVector.logor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.BitVector.logor_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.BitVector.logor_vec.fuel_instrumented))
; Equation for FStar.UInt.logor
;;; Fact-ids: Name FStar.UInt.logor; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(305,4-305,9); use=FStar.UInt.fsti(305,4-305,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.logor @x0 @x1 @x2)
     (FStar.UInt.from_vec
      @x0
      (FStar.BitVector.logor_vec @x0 (FStar.UInt.to_vec @x0 @x1) (FStar.UInt.to_vec @x0 @x2))))
    :pattern ((FStar.UInt.logor @x0 @x1 @x2))
    :qid equation_FStar.UInt.logor))
  :named equation_FStar.UInt.logor))
; Equation for fuel-instrumented recursive function: FStar.BitVector.logor_vec
;;; Fact-ids: Name FStar.BitVector.logor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(67,8-67,17); use=FStar.BitVector.fsti(67,8-67,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.BitVector.bv_t @x1))
      (HasType @x3 (FStar.BitVector.bv_t @x1)))
     (=
      (FStar.BitVector.logor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 (Prims.op_Equality Prims.int @x1 (BoxInt 1))))
       (ite
        (= @lb4 (BoxBool true))
        (FStar.Seq.Base.create
         U_zero
         Prims.bool
         (BoxInt 1)
         (Prims.op_BarBar
          (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))
          (FStar.Seq.Base.index U_zero Prims.bool @x3 (BoxInt 0))))
        (FStar.Seq.Base.append
         U_zero
         Prims.bool
         (FStar.Seq.Base.create
          U_zero
          Prims.bool
          (BoxInt 1)
          (Prims.op_BarBar
           (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))
           (FStar.Seq.Base.index U_zero Prims.bool @x3 (BoxInt 0))))
         (FStar.BitVector.logor_vec.fuel_instrumented
          @u0
          (Prims.op_Subtraction @x1 (BoxInt 1))
          (FStar.Seq.Base.slice U_zero Prims.bool @x2 (BoxInt 1) @x1)
          (FStar.Seq.Base.slice U_zero Prims.bool @x3 (BoxInt 1) @x1)))))))
    :weight 0
    :pattern ((FStar.BitVector.logor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.BitVector.logor_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.BitVector.logor_vec.fuel_instrumented))
; Lemma: FStar.BitVector.logor_vec_definition
;;; Fact-ids: Name FStar.BitVector.logor_vec_definition; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (FStar.BitVector.bv_t @x0))
      (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.BitVector.fsti(74,21-74,74); use=FStar.BitVector.fsti(74,21-74,74)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.logor_vec.fuel_instrumented ZFuel @x0 @x1 @x2)
       @x3)
      (Prims.op_BarBar
       (FStar.Seq.Base.index U_zero Prims.bool @x1 @x3)
       (FStar.Seq.Base.index U_zero Prims.bool @x2 @x3))))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.logor_vec.fuel_instrumented ZFuel @x0 @x1 @x2)
       @x3))
    :qid lemma_FStar.BitVector.logor_vec_definition))
  :named lemma_FStar.BitVector.logor_vec_definition))
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.BitVector.logor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(67,8-67,17); use=FStar.BitVector.fsti(67,8-67,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.BitVector.bv_t @x1))
      (HasType @x3 (FStar.BitVector.bv_t @x1)))
     (HasType
      (FStar.BitVector.logor_vec.fuel_instrumented @u0 @x1 @x2 @x3)
      (FStar.BitVector.bv_t @x1)))
    :pattern ((FStar.BitVector.logor_vec.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.BitVector.logor_vec.fuel_instrumented))
  :named token_correspondence_FStar.BitVector.logor_vec.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.BitVector.logor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(67,8-67,17); use=FStar.BitVector.fsti(67,8-67,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (FStar.BitVector.bv_t @x0)))
     (HasType (FStar.BitVector.logor_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.logor_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.logor_vec))
  :named typing_FStar.BitVector.logor_vec))
; free var typing
;;; Fact-ids: Name FStar.UInt.logor; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(305,4-305,9); use=FStar.UInt.fsti(305,4-305,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.logor @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.logor @x0 @x1 @x2))
    :qid typing_FStar.UInt.logor))
  :named typing_FStar.UInt.logor))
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n) (i: Prims.nat{i < n}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt.nth (FStar.UInt.logor a b) i = (FStar.UInt.nth a i || FStar.UInt.nth b i) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logor_definition’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(168,32-168,34)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.UInt.fsti(324,17-324,59); use=FStar.UInt.fst(168,32-168,34)
              (or
               label_2
               ;; def=FStar.UInt.fsti(324,17-324,59); use=FStar.UInt.fst(168,32-168,34)
               (=
                (FStar.UInt.nth @x0 (FStar.UInt.logor @x0 @x1 @x2) @x3)
                (Prims.op_BarBar (FStar.UInt.nth @x0 @x1 @x3) (FStar.UInt.nth @x0 @x2 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(168,32-168,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(168,32-168,34)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(168,32-168,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(168,32-168,34)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x4 @x5)))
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

; QUERY ID: (FStar.UInt.logor_definition, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let logor_definition’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(168,32-168,34)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(168,22-168,23)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(168,32-168,34)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(168,32-168,34)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(168,22-168,23)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(168,32-168,34)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logor_definition, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.lognot_definition’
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
   ;; def=FStar.UInt.fsti(327,0-330,35); use=FStar.UInt.fsti(327,0-330,35)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 Prims.pos)
       ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(327,42-327,43)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(327,42-327,43)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(327,42-327,43)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt.lognot_definition, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.lognot_vec (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.BitVector.lognot_vec.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.UInt.lognot (Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.BitVector.lognot_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(78,8-78,18); use=FStar.BitVector.fsti(78,8-78,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.BitVector.lognot_vec @x0 @x1)
     (FStar.BitVector.lognot_vec.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.BitVector.lognot_vec @x0 @x1))
    :qid @fuel_correspondence_FStar.BitVector.lognot_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.BitVector.lognot_vec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.BitVector.lognot_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(78,8-78,18); use=FStar.BitVector.fsti(78,8-78,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.lognot_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
     (FStar.BitVector.lognot_vec.fuel_instrumented ZFuel @x1 @x2))
    :pattern ((FStar.BitVector.lognot_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid @fuel_irrelevance_FStar.BitVector.lognot_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.BitVector.lognot_vec.fuel_instrumented))
; Equation for FStar.UInt.lognot
;;; Fact-ids: Name FStar.UInt.lognot; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(308,4-308,10); use=FStar.UInt.fsti(308,4-308,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt.lognot @x0 @x1)
     (FStar.UInt.from_vec @x0 (FStar.BitVector.lognot_vec @x0 (FStar.UInt.to_vec @x0 @x1))))
    :pattern ((FStar.UInt.lognot @x0 @x1))
    :qid equation_FStar.UInt.lognot))
  :named equation_FStar.UInt.lognot))
; Equation for fuel-instrumented recursive function: FStar.BitVector.lognot_vec
;;; Fact-ids: Name FStar.BitVector.lognot_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(78,8-78,18); use=FStar.BitVector.fsti(78,8-78,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.pos) (HasType @x2 (FStar.BitVector.bv_t @x1)))
     (=
      (FStar.BitVector.lognot_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
      (let ((@lb3 (Prims.op_Equality Prims.int @x1 (BoxInt 1))))
       (ite
        (= @lb3 (BoxBool true))
        (FStar.Seq.Base.create
         U_zero
         Prims.bool
         (BoxInt 1)
         (Prims.op_Negation (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))))
        (FStar.Seq.Base.append
         U_zero
         Prims.bool
         (FStar.Seq.Base.create
          U_zero
          Prims.bool
          (BoxInt 1)
          (Prims.op_Negation (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))))
         (FStar.BitVector.lognot_vec.fuel_instrumented
          @u0
          (Prims.op_Subtraction @x1 (BoxInt 1))
          (FStar.Seq.Base.slice U_zero Prims.bool @x2 (BoxInt 1) @x1)))))))
    :weight 0
    :pattern ((FStar.BitVector.lognot_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid equation_with_fuel_FStar.BitVector.lognot_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.BitVector.lognot_vec.fuel_instrumented))
; Lemma: FStar.BitVector.lognot_vec_definition
;;; Fact-ids: Name FStar.BitVector.lognot_vec_definition; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.BitVector.fsti(85,21-85,64); use=FStar.BitVector.fsti(85,21-85,64)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.lognot_vec.fuel_instrumented ZFuel @x0 @x1)
       @x2)
      (Prims.op_Negation (FStar.Seq.Base.index U_zero Prims.bool @x1 @x2))))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.lognot_vec.fuel_instrumented ZFuel @x0 @x1)
       @x2))
    :qid lemma_FStar.BitVector.lognot_vec_definition))
  :named lemma_FStar.BitVector.lognot_vec_definition))
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.BitVector.lognot_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(78,8-78,18); use=FStar.BitVector.fsti(78,8-78,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.pos) (HasType @x2 (FStar.BitVector.bv_t @x1)))
     (HasType (FStar.BitVector.lognot_vec.fuel_instrumented @u0 @x1 @x2) (FStar.BitVector.bv_t @x1)))
    :pattern ((FStar.BitVector.lognot_vec.fuel_instrumented @u0 @x1 @x2))
    :qid token_correspondence_FStar.BitVector.lognot_vec.fuel_instrumented))
  :named token_correspondence_FStar.BitVector.lognot_vec.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.BitVector.lognot_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(78,8-78,18); use=FStar.BitVector.fsti(78,8-78,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BitVector.bv_t @x0)))
     (HasType (FStar.BitVector.lognot_vec @x0 @x1) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.lognot_vec @x0 @x1))
    :qid typing_FStar.BitVector.lognot_vec))
  :named typing_FStar.BitVector.lognot_vec))
; free var typing
;;; Fact-ids: Name FStar.UInt.lognot; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(308,4-308,10); use=FStar.UInt.fsti(308,4-308,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.lognot @x0 @x1) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.lognot @x0 @x1))
    :qid typing_FStar.UInt.lognot))
  :named typing_FStar.UInt.lognot))
; free var typing
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.op_Negation @x0) Prims.bool))
    :pattern ((Prims.op_Negation @x0))
    :qid typing_Prims.op_Negation))
  :named typing_Prims.op_Negation))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (i: Prims.nat{i < n}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt.nth (FStar.UInt.lognot a) i = Prims.op_Negation (FStar.UInt.nth a i) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lognot_definition’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(170,31-170,33)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.UInt.fsti(329,17-329,50); use=FStar.UInt.fst(170,31-170,33)
              (or
               label_2
               ;; def=FStar.UInt.fsti(329,17-329,50); use=FStar.UInt.fst(170,31-170,33)
               (=
                (FStar.UInt.nth @x0 (FStar.UInt.lognot @x0 @x1) @x2)
                (Prims.op_Negation (FStar.UInt.nth @x0 @x1 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(170,31-170,33)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(170,31-170,33)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(170,31-170,33)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(170,31-170,33)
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

; QUERY ID: (FStar.UInt.lognot_definition, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let lognot_definition’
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
       (HasType @x0 Prims.pos)
       ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(170,31-170,33)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(170,23-170,24)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(170,31-170,33)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt.lognot_definition, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n).
;   (n > 0 ==> n >= 0) /\
;   (n > 0 ==> n >= 0) /\ (forall (any_result: Prims.pos). n == any_result ==> FStar.UInt.size 1 n)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let minus’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(334,46-335,22)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(335,2-335,22)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(334,46-334,47)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(335,2-335,22)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(335,2-335,22)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(334,29-334,30)
        (or
         label_2
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(335,2-335,22)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(335,2-335,22)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Prims.pos)
           ;; def=FStar.UInt.fsti(98,14-334,13); use=FStar.UInt.fsti(335,2-335,22)
           (= @x0 @x2))
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(335,21-335,22)
          (or
           label_3
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(335,21-335,22)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(335,21-335,22)
            (FStar.UInt.size (BoxInt 1) @x0))))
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

; QUERY ID: (FStar.UInt.minus, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let minus’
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
       (HasType @x0 Prims.pos)
       ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(335,2-335,22)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(334,29-334,30)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(335,2-335,22)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt.minus, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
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
 (! ;; def=FStar.UInt.fsti(341,18-341,22); use=FStar.UInt.fsti(341,2-341,7)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.UInt.uint_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos)
;     (a: FStar.UInt.uint_t n)
;     (b: FStar.UInt.uint_t n)
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Type0).
;             FStar.UInt.uint_t n == any_result ==> Prims.hasEq (FStar.UInt.uint_t n))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.logand_commutative’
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
   ;; def=FStar.UInt.fsti(340,0-341,65); use=FStar.UInt.fsti(340,0-341,65)
   (and
    ;; def=FStar.UInt.fsti(340,0-341,65); use=FStar.UInt.fsti(340,0-341,65)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.UInt.fsti(340,0-341,65); use=FStar.UInt.fsti(340,0-341,65)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(340,43-340,44)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(340,43-340,44)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(340,43-340,44)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.UInt.fsti(340,0-341,65); use=FStar.UInt.fsti(340,0-341,65)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.UInt.uint_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(340,57-340,58)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(340,57-340,58)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(340,57-340,58)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.UInt.fsti(340,0-341,65); use=FStar.UInt.fsti(340,0-341,65)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(341,33-341,64)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(341,42-341,43)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(341,42-341,43)
         (or
          label_3
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(341,42-341,43)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(341,33-341,64)
        (forall ((@x4 Term))
         (! (implies
           (and
            (HasType @x4 Prims.pos)
            ;; def=FStar.UInt.fsti(53,13-340,26); use=FStar.UInt.fsti(341,33-341,64)
            (= @x0 @x4))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(341,33-341,64)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 (Tm_type U_zero))
               ;; def=Prims.fst(556,34-556,40); use=FStar.UInt.fsti(341,34-341,49)
               (= (FStar.UInt.uint_t @x0) @x5))
              ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(341,34-341,40)
              (or
               label_4
               ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(341,34-341,40)
               (Valid
                ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(341,34-341,40)
                (Prims.hasEq U_zero (FStar.UInt.uint_t @x0)))))
             :qid @query.4)))
          :qid @query.3))))
      :qid @query.2))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logand_commutative, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.UInt.logand_definition
;;; Fact-ids: Name FStar.UInt.logand_definition; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0))
      (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.UInt.fsti(314,17-314,60); use=FStar.UInt.fst(164,4-164,21)
     (=
      (FStar.UInt.nth @x0 (FStar.UInt.logand @x0 @x1 @x2) @x3)
      (Prims.op_AmpAmp (FStar.UInt.nth @x0 @x1 @x3) (FStar.UInt.nth @x0 @x2 @x3))))
    :pattern ((FStar.UInt.nth @x0 (FStar.UInt.logand @x0 @x1 @x2) @x3))
    :qid lemma_FStar.UInt.logand_definition))
  :named lemma_FStar.UInt.logand_definition))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt.logand a b = FStar.UInt.logand b a ==> p pure_result) ==>
;     (forall (i: Prims.nat{i < n}).
;         FStar.UInt.nth (FStar.UInt.logand a b) i = FStar.UInt.nth (FStar.UInt.logand b a) i) /\
;     (forall (pure_result: Prims.unit).
;         FStar.UInt.logand a b = FStar.UInt.logand b a ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logand_commutative’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(172,32-172,76)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.UInt.fsti(341,33-341,64); use=FStar.UInt.fst(172,32-172,76)
              (or
               label_2
               ;; def=FStar.UInt.fsti(341,33-341,64); use=FStar.UInt.fst(172,32-172,76)
               (= (FStar.UInt.logand @x0 @x1 @x2) (FStar.UInt.logand @x0 @x2 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(172,32-172,76)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(172,32-172,76)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(172,32-172,76)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(172,32-172,76)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(172,32-172,76)
         (and
          ;; def=FStar.UInt.fsti(274,18-274,58); use=FStar.UInt.fst(172,32-172,41)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
             ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fst(172,32-172,41)
             (or
              label_3
              ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fst(172,32-172,41)
              (=
               (FStar.UInt.nth @x0 (FStar.UInt.logand @x0 @x1 @x2) @x4)
               (FStar.UInt.nth @x0 (FStar.UInt.logand @x0 @x2 @x1) @x4))))
            :qid @query.3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(172,32-172,76)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.unit)
              ;; def=FStar.UInt.fsti(275,17-275,22); use=FStar.UInt.fst(172,32-172,41)
              (= (FStar.UInt.logand @x0 @x1 @x2) (FStar.UInt.logand @x0 @x2 @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(172,32-172,76)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(172,32-172,76)
              (ApplyTT @x3 @x4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logand_commutative, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let logand_commutative’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(172,32-172,76)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(172,24-172,25)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(172,32-172,76)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(172,32-172,76)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(172,24-172,25)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(172,32-172,76)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logand_commutative, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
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
 (! ;; def=FStar.UInt.fsti(344,18-344,22); use=FStar.UInt.fsti(344,2-344,7)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.UInt.uint_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (b: FStar.UInt.uint_t n).
;             (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;             n > 0 ==> n >= 0))) /\
; (forall (n: Prims.pos)
;     (a: FStar.UInt.uint_t n)
;     (b: FStar.UInt.uint_t n)
;     (c: FStar.UInt.uint_t n)
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Type0).
;             FStar.UInt.uint_t n == any_result ==> Prims.hasEq (FStar.UInt.uint_t n))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.logand_associative’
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
   ;; def=FStar.UInt.fsti(343,0-345,77); use=FStar.UInt.fsti(343,0-345,77)
   (and
    ;; def=FStar.UInt.fsti(343,0-345,77); use=FStar.UInt.fsti(343,0-345,77)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.UInt.fsti(343,0-345,77); use=FStar.UInt.fsti(343,0-345,77)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(343,43-343,44)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(343,43-343,44)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(343,43-343,44)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.UInt.fsti(343,0-345,77); use=FStar.UInt.fsti(343,0-345,77)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=FStar.UInt.fsti(343,0-345,77); use=FStar.UInt.fsti(343,0-345,77)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(343,57-343,58)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(343,57-343,58)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(343,57-343,58)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.UInt.fsti(343,0-345,77); use=FStar.UInt.fsti(343,0-345,77)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 (FStar.UInt.uint_t @x0))
                ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(343,71-343,72)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(343,71-343,72)
               (or
                label_3
                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(343,71-343,72)
                (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.UInt.fsti(343,0-345,77); use=FStar.UInt.fsti(343,0-345,77)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (FStar.UInt.uint_t @x0))
        (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(345,17-345,76)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(345,26-345,27)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(345,26-345,27)
         (or
          label_4
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(345,26-345,27)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(345,17-345,76)
        (forall ((@x5 Term))
         (! (implies
           (and
            (HasType @x5 Prims.pos)
            ;; def=FStar.UInt.fsti(53,13-343,26); use=FStar.UInt.fsti(345,17-345,76)
            (= @x0 @x5))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(345,17-345,76)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 (Tm_type U_zero))
               ;; def=Prims.fst(556,34-556,40); use=FStar.UInt.fsti(345,18-345,47)
               (= (FStar.UInt.uint_t @x0) @x6))
              ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(345,18-345,24)
              (or
               label_5
               ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(345,18-345,24)
               (Valid
                ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(345,18-345,24)
                (Prims.hasEq U_zero (FStar.UInt.uint_t @x0)))))
             :qid @query.5)))
          :qid @query.4))))
      :qid @query.3))))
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

; QUERY ID: (FStar.UInt.logand_associative, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n) (c: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt.logand (FStar.UInt.logand a b) c = FStar.UInt.logand a (FStar.UInt.logand b c) ==>
;         p pure_result) ==>
;     (forall (i: Prims.nat{i < n}).
;         FStar.UInt.nth (FStar.UInt.logand (FStar.UInt.logand a b) c) i =
;         FStar.UInt.nth (FStar.UInt.logand a (FStar.UInt.logand b c)) i) /\
;     (forall (pure_result: Prims.unit).
;         FStar.UInt.logand (FStar.UInt.logand a b) c = FStar.UInt.logand a (FStar.UInt.logand b c) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logand_associative’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(174,34-174,106)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.UInt.fsti(345,17-345,76); use=FStar.UInt.fst(174,34-174,106)
              (or
               label_2
               ;; def=FStar.UInt.fsti(345,17-345,76); use=FStar.UInt.fst(174,34-174,106)
               (=
                (FStar.UInt.logand @x0 (FStar.UInt.logand @x0 @x1 @x2) @x3)
                (FStar.UInt.logand @x0 @x1 (FStar.UInt.logand @x0 @x2 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(174,34-174,106)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(174,34-174,106)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(174,34-174,106)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(174,34-174,106)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(174,34-174,106)
         (and
          ;; def=FStar.UInt.fsti(274,18-274,58); use=FStar.UInt.fst(174,34-174,43)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
             ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fst(174,34-174,43)
             (or
              label_3
              ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fst(174,34-174,43)
              (=
               (FStar.UInt.nth @x0 (FStar.UInt.logand @x0 (FStar.UInt.logand @x0 @x1 @x2) @x3) @x5)
               (FStar.UInt.nth @x0 (FStar.UInt.logand @x0 @x1 (FStar.UInt.logand @x0 @x2 @x3)) @x5))))
            :qid @query.3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(174,34-174,106)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.unit)
              ;; def=FStar.UInt.fsti(275,17-275,22); use=FStar.UInt.fst(174,34-174,43)
              (=
               (FStar.UInt.logand @x0 (FStar.UInt.logand @x0 @x1 @x2) @x3)
               (FStar.UInt.logand @x0 @x1 (FStar.UInt.logand @x0 @x2 @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(174,34-174,106)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(174,34-174,106)
              (ApplyTT @x4 @x5)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logand_associative, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (b: FStar.UInt.uint_t n).
;           (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;           n > 0 ==> n >= 0))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let logand_associative’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(174,34-174,106)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(174,24-174,25)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(174,34-174,106)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(174,34-174,106)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(174,24-174,25)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(174,34-174,106)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (FStar.UInt.uint_t @x0))
               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(174,34-174,106)
               (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(174,24-174,25)
              (or
               label_3
               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(174,34-174,106)
               (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
             :qid @query.2))))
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

; QUERY ID: (FStar.UInt.logand_associative, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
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
 (! ;; def=FStar.UInt.fsti(348,18-348,22); use=FStar.UInt.fsti(348,2-348,7)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0) /\
; (forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Type0).
;             FStar.UInt.uint_t n == any_result ==> Prims.hasEq (FStar.UInt.uint_t n))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.logand_self’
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
   ;; def=FStar.UInt.fsti(347,0-348,53); use=FStar.UInt.fsti(347,0-348,53)
   (and
    ;; def=FStar.UInt.fsti(347,0-348,53); use=FStar.UInt.fsti(347,0-348,53)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(347,36-347,37)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(347,36-347,37)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(347,36-347,37)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.UInt.fsti(347,0-348,53); use=FStar.UInt.fsti(347,0-348,53)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(348,33-348,52)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(348,42-348,43)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(348,42-348,43)
         (or
          label_2
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(348,42-348,43)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(348,33-348,52)
        (forall ((@x3 Term))
         (! (implies
           (and
            (HasType @x3 Prims.pos)
            ;; def=FStar.UInt.fsti(53,13-347,19); use=FStar.UInt.fsti(348,33-348,52)
            (= @x0 @x3))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(348,33-348,52)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Tm_type U_zero))
               ;; def=Prims.fst(556,34-556,40); use=FStar.UInt.fsti(348,34-348,49)
               (= (FStar.UInt.uint_t @x0) @x4))
              ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(348,34-348,40)
              (or
               label_3
               ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(348,34-348,40)
               (Valid
                ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(348,34-348,40)
                (Prims.hasEq U_zero (FStar.UInt.uint_t @x0)))))
             :qid @query.3)))
          :qid @query.2))))
      :qid @query.1))))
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

; QUERY ID: (FStar.UInt.logand_self, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.UInt.logand a a = a ==> p pure_result) ==>
;     (forall (i: Prims.nat{i < n}). FStar.UInt.nth (FStar.UInt.logand a a) i = FStar.UInt.nth a i) /\
;     (forall (pure_result: Prims.unit). FStar.UInt.logand a a = a ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logand_self’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(176,23-176,53)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.UInt.fsti(348,33-348,52); use=FStar.UInt.fst(176,23-176,53)
              (or
               label_2
               ;; def=FStar.UInt.fsti(348,33-348,52); use=FStar.UInt.fst(176,23-176,53)
               (= (FStar.UInt.logand @x0 @x1 @x1) @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(176,23-176,53)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(176,23-176,53)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(176,23-176,53)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(176,23-176,53)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(176,23-176,53)
         (and
          ;; def=FStar.UInt.fsti(274,18-274,58); use=FStar.UInt.fst(176,23-176,32)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
             ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fst(176,23-176,32)
             (or
              label_3
              ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fst(176,23-176,32)
              (=
               (FStar.UInt.nth @x0 (FStar.UInt.logand @x0 @x1 @x1) @x3)
               (FStar.UInt.nth @x0 @x1 @x3))))
            :qid @query.3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(176,23-176,53)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.unit)
              ;; def=FStar.UInt.fsti(275,17-275,22); use=FStar.UInt.fst(176,23-176,32)
              (= (FStar.UInt.logand @x0 @x1 @x1) @x1))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(176,23-176,53)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(176,23-176,53)
              (ApplyTT @x2 @x3)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logand_self, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let logand_self’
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
       (HasType @x0 Prims.pos)
       ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(176,23-176,53)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(176,17-176,18)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(176,23-176,53)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt.logand_self, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.UInt.zero_from_vec_lemma
;;; Fact-ids: Name FStar.UInt.zero_from_vec_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.pos)
     ;; def=FStar.UInt.fsti(242,33-242,64); use=FStar.UInt.fst(130,4-130,23)
     (=
      (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 (FStar.BitVector.zero_vec @x0))
      (FStar.UInt.zero @x0)))
    :pattern ((FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 (FStar.BitVector.zero_vec @x0)))
    :qid lemma_FStar.UInt.zero_from_vec_lemma))
  :named lemma_FStar.UInt.zero_from_vec_lemma))
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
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
 (! ;; def=FStar.UInt.fsti(351,18-351,22); use=FStar.UInt.fsti(351,2-351,7)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0) /\
; (forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Type0).
;             FStar.UInt.uint_t n == any_result ==>
;             Prims.hasEq (FStar.UInt.uint_t n) /\
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.UInt.uint_t n ==>
;                 FStar.UInt.uint_t n == return_val ==>
;                 (n > 0 ==> n >= 0) /\
;                 (forall (any_result: Prims.pos).
;                     n == any_result ==>
;                     (forall (any_result: FStar.UInt.uint_t n).
;                         FStar.UInt.zero n == any_result ==>
;                         (forall (any_result: FStar.UInt.uint_t n).
;                             FStar.UInt.logand a (FStar.UInt.zero n) == any_result ==>
;                             n > 0 ==> n >= 0)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.logand_lemma_1’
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
   ;; def=FStar.UInt.fsti(350,0-351,65); use=FStar.UInt.fsti(350,0-351,65)
   (and
    ;; def=FStar.UInt.fsti(350,0-351,65); use=FStar.UInt.fsti(350,0-351,65)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(350,39-350,40)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(350,39-350,40)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(350,39-350,40)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.UInt.fsti(350,0-351,65); use=FStar.UInt.fsti(350,0-351,65)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(351,33-351,64)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(351,42-351,43)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(351,42-351,43)
         (or
          label_2
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(351,42-351,43)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(351,33-351,64)
        (forall ((@x3 Term))
         (! (implies
           (and
            (HasType @x3 Prims.pos)
            ;; def=FStar.UInt.fsti(53,13-350,22); use=FStar.UInt.fsti(351,33-351,64)
            (= @x0 @x3))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(351,33-351,64)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Tm_type U_zero))
               ;; def=Prims.fst(556,34-556,40); use=FStar.UInt.fsti(351,34-351,56)
               (= (FStar.UInt.uint_t @x0) @x4))
              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(351,33-351,64)
              (and
               ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(351,34-351,40)
               (or
                label_3
                ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(351,34-351,40)
                (Valid
                 ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(351,34-351,40)
                 (Prims.hasEq U_zero (FStar.UInt.uint_t @x0))))
               ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(351,33-351,64)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Prims.eqtype)
                   ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(351,33-351,64)
                   (= @x5 (FStar.UInt.uint_t @x0))
                   ;; def=Prims.fst(556,31-556,32); use=FStar.UInt.fsti(351,33-351,64)
                   (= (FStar.UInt.uint_t @x0) @x5))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(351,33-351,64)
                  (and
                   (implies
                    ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(351,52-351,53)
                    (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(351,52-351,53)
                    (or
                     label_4
                     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(351,52-351,53)
                     (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(351,33-351,64)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 Prims.pos)
                       ;; def=FStar.UInt.fsti(57,10-350,22); use=FStar.UInt.fsti(351,33-351,64)
                       (= @x0 @x6))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(351,33-351,64)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 (FStar.UInt.uint_t @x0))
                          ;; def=FStar.UInt.fsti(299,34-351,54); use=FStar.UInt.fsti(351,33-351,64)
                          (= (FStar.UInt.zero @x0) @x7))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(351,33-351,64)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType @x8 (FStar.UInt.uint_t @x0))
                             ;; def=FStar.UInt.fsti(351,33-351,64); use=FStar.UInt.fsti(351,33-351,64)
                             (= (FStar.UInt.logand @x0 @x1 (FStar.UInt.zero @x0)) @x8)
                             ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(351,62-351,63)
                             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(351,62-351,63)
                            (or
                             label_5
                             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(351,62-351,63)
                             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                           :qid @query.7)))
                        :qid @query.6)))
                     :qid @query.5))))
                 :qid @query.4))))
             :qid @query.3)))
          :qid @query.2))))
      :qid @query.1))))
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

; QUERY ID: (FStar.UInt.logand_lemma_1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.UInt.zero_nth_lemma
;;; Fact-ids: Name FStar.UInt.zero_nth_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.UInt.fsti(279,33-279,55); use=FStar.UInt.fst(156,4-156,18)
     (= (FStar.UInt.nth @x0 (FStar.UInt.zero @x0) @x1) (BoxBool false)))
    :pattern ((FStar.UInt.nth @x0 (FStar.UInt.zero @x0) @x1))
    :qid lemma_FStar.UInt.zero_nth_lemma))
  :named lemma_FStar.UInt.zero_nth_lemma))
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt.logand a (FStar.UInt.zero n) = FStar.UInt.zero n ==> p pure_result) ==>
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: FStar.UInt.uint_t n).
;             FStar.UInt.zero n == any_result ==>
;             (forall (any_result: FStar.UInt.uint_t n).
;                 FStar.UInt.logand a (FStar.UInt.zero n) == any_result ==>
;                 (n > 0 ==> n >= 0) /\
;                 (forall (any_result: Prims.pos).
;                     n == any_result ==>
;                     (forall (any_result: FStar.UInt.uint_t n).
;                         FStar.UInt.zero n == any_result ==>
;                         (forall (i: Prims.nat{i < n}).
;                             FStar.UInt.nth (FStar.UInt.logand a (FStar.UInt.zero n)) i =
;                             FStar.UInt.nth (FStar.UInt.zero n) i) /\
;                         (forall (pure_result: Prims.unit).
;                             FStar.UInt.logand a (FStar.UInt.zero n) = FStar.UInt.zero n ==>
;                             p pure_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logand_lemma_1’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(178,26-178,70)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.UInt.fsti(351,33-351,64); use=FStar.UInt.fst(178,26-178,70)
              (or
               label_2
               ;; def=FStar.UInt.fsti(351,33-351,64); use=FStar.UInt.fst(178,26-178,70)
               (= (FStar.UInt.logand @x0 @x1 (FStar.UInt.zero @x0)) (FStar.UInt.zero @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(178,26-178,70)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(178,26-178,70)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(178,26-178,70)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(178,26-178,70)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(178,26-178,70)
         (and
          (implies
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(178,58-178,59)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(178,58-178,59)
           (or
            label_3
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(178,58-178,59)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(178,26-178,70)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.pos)
              ;; def=FStar.UInt.fsti(57,10-57,11); use=FStar.UInt.fst(178,26-178,70)
              (= @x0 @x3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(178,26-178,70)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.UInt.uint_t @x0))
                 ;; def=FStar.UInt.fsti(299,34-299,35); use=FStar.UInt.fst(178,26-178,70)
                 (= (FStar.UInt.zero @x0) @x4))
                ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(178,26-178,70)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 (FStar.UInt.uint_t @x0))
                    ;; def=FStar.UInt.fsti(273,25-273,26); use=FStar.UInt.fst(178,26-178,70)
                    (= (FStar.UInt.logand @x0 @x1 (FStar.UInt.zero @x0)) @x5))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(178,26-178,70)
                   (and
                    (implies
                     ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(178,68-178,69)
                     (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(178,68-178,69)
                     (or
                      label_4
                      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(178,68-178,69)
                      (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(178,26-178,70)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 Prims.pos)
                        ;; def=FStar.UInt.fsti(57,10-57,11); use=FStar.UInt.fst(178,26-178,70)
                        (= @x0 @x6))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(178,26-178,70)
                       (forall ((@x7 Term))
                        (! (implies
                          (and
                           (HasType @x7 (FStar.UInt.uint_t @x0))
                           ;; def=FStar.UInt.fsti(273,39-273,40); use=FStar.UInt.fst(178,26-178,70)
                           (= (FStar.UInt.zero @x0) @x7))
                          ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(178,26-178,35)
                          (and
                           ;; def=FStar.UInt.fsti(274,18-274,58); use=FStar.UInt.fst(178,26-178,35)
                           (forall ((@x8 Term))
                            (! (implies
                              (HasType @x8 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
                              ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fst(178,26-178,35)
                              (or
                               label_5
                               ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fst(178,26-178,35)
                               (=
                                (FStar.UInt.nth
                                 @x0
                                 (FStar.UInt.logand @x0 @x1 (FStar.UInt.zero @x0))
                                 @x8)
                                (FStar.UInt.nth @x0 (FStar.UInt.zero @x0) @x8))))
                             :qid @query.8))
                           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(178,26-178,35)
                           (forall ((@x8 Term))
                            (! (implies
                              (and
                               (HasType @x8 Prims.unit)
                               ;; def=FStar.UInt.fsti(275,17-275,22); use=FStar.UInt.fst(178,26-178,35)
                               (=
                                (FStar.UInt.logand @x0 @x1 (FStar.UInt.zero @x0))
                                (FStar.UInt.zero @x0)))
                              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(178,26-178,35)
                              (Valid
                               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(178,26-178,35)
                               (ApplyTT @x2 @x8)))
                             :qid @query.9))))
                         :qid @query.7)))
                      :qid @query.6))))
                  :qid @query.5)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logand_lemma_1, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let logand_lemma_1’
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
       (HasType @x0 Prims.pos)
       ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(178,26-178,70)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(178,20-178,21)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(178,26-178,70)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt.logand_lemma_1, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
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
 (! ;; def=FStar.UInt.fsti(354,18-354,22); use=FStar.UInt.fsti(354,2-354,7)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0) /\
; (forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Type0).
;             FStar.UInt.uint_t n == any_result ==>
;             Prims.hasEq (FStar.UInt.uint_t n) /\
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.UInt.uint_t n ==>
;                 FStar.UInt.uint_t n == return_val ==> n > 0 ==> n >= 0))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.logand_lemma_2’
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
   ;; def=FStar.UInt.fsti(353,0-354,60); use=FStar.UInt.fsti(353,0-354,60)
   (and
    ;; def=FStar.UInt.fsti(353,0-354,60); use=FStar.UInt.fsti(353,0-354,60)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(353,39-353,40)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(353,39-353,40)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(353,39-353,40)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.UInt.fsti(353,0-354,60); use=FStar.UInt.fsti(353,0-354,60)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(354,33-354,59)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(354,42-354,43)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(354,42-354,43)
         (or
          label_2
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(354,42-354,43)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(354,33-354,59)
        (forall ((@x3 Term))
         (! (implies
           (and
            (HasType @x3 Prims.pos)
            ;; def=FStar.UInt.fsti(53,13-353,22); use=FStar.UInt.fsti(354,33-354,59)
            (= @x0 @x3))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(354,33-354,59)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Tm_type U_zero))
               ;; def=Prims.fst(556,34-556,40); use=FStar.UInt.fsti(354,34-354,56)
               (= (FStar.UInt.uint_t @x0) @x4))
              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(354,33-354,59)
              (and
               ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(354,34-354,40)
               (or
                label_3
                ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(354,34-354,40)
                (Valid
                 ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(354,34-354,40)
                 (Prims.hasEq U_zero (FStar.UInt.uint_t @x0))))
               ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(354,33-354,59)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Prims.eqtype)
                   ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(354,33-354,59)
                   (= @x5 (FStar.UInt.uint_t @x0))
                   ;; def=Prims.fst(556,31-556,32); use=FStar.UInt.fsti(354,33-354,59)
                   (= (FStar.UInt.uint_t @x0) @x5)
                   ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(354,52-354,53)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(354,52-354,53)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(354,52-354,53)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.4))))
             :qid @query.3)))
          :qid @query.2))))
      :qid @query.1))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logand_lemma_2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.UInt.ones_from_vec_lemma
;;; Fact-ids: Name FStar.UInt.ones_from_vec_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.pos)
     ;; def=FStar.UInt.fsti(265,33-265,64); use=FStar.UInt.fst(149,4-149,23)
     (=
      (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 (FStar.BitVector.ones_vec @x0))
      (FStar.UInt.ones @x0)))
    :pattern ((FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 (FStar.BitVector.ones_vec @x0)))
    :qid lemma_FStar.UInt.ones_from_vec_lemma))
  :named lemma_FStar.UInt.ones_from_vec_lemma))
; Lemma: FStar.UInt.ones_nth_lemma
;;; Fact-ids: Name FStar.UInt.ones_nth_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.UInt.fsti(295,33-295,56); use=FStar.UInt.fst(162,4-162,18)
     (= (FStar.UInt.nth @x0 (FStar.UInt.ones @x0) @x1) (BoxBool true)))
    :pattern ((FStar.UInt.nth @x0 (FStar.UInt.ones @x0) @x1))
    :qid lemma_FStar.UInt.ones_nth_lemma))
  :named lemma_FStar.UInt.ones_nth_lemma))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.UInt.logand a (FStar.UInt.ones n) = a ==> p pure_result
;     ) ==>
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: FStar.UInt.uint_t n).
;             FStar.UInt.ones n == any_result ==>
;             (forall (any_result: FStar.UInt.uint_t n).
;                 FStar.UInt.logand a (FStar.UInt.ones n) == any_result ==>
;                 (forall (i: Prims.nat{i < n}).
;                     FStar.UInt.nth (FStar.UInt.logand a (FStar.UInt.ones n)) i = FStar.UInt.nth a i) /\
;                 (forall (pure_result: Prims.unit).
;                     FStar.UInt.logand a (FStar.UInt.ones n) = a ==> p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logand_lemma_2’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(180,26-180,63)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.UInt.fsti(354,33-354,59); use=FStar.UInt.fst(180,26-180,63)
              (or
               label_2
               ;; def=FStar.UInt.fsti(354,33-354,59); use=FStar.UInt.fst(180,26-180,63)
               (= (FStar.UInt.logand @x0 @x1 (FStar.UInt.ones @x0)) @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(180,26-180,63)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(180,26-180,63)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(180,26-180,63)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(180,26-180,63)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(180,26-180,63)
         (and
          (implies
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(180,58-180,59)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(180,58-180,59)
           (or
            label_3
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(180,58-180,59)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(180,26-180,63)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.pos)
              ;; def=FStar.UInt.fsti(64,10-64,11); use=FStar.UInt.fst(180,26-180,63)
              (= @x0 @x3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(180,26-180,63)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.UInt.uint_t @x0))
                 ;; def=FStar.UInt.fsti(299,34-299,35); use=FStar.UInt.fst(180,26-180,63)
                 (= (FStar.UInt.ones @x0) @x4))
                ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(180,26-180,63)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 (FStar.UInt.uint_t @x0))
                    ;; def=FStar.UInt.fsti(273,25-273,26); use=FStar.UInt.fst(180,26-180,63)
                    (= (FStar.UInt.logand @x0 @x1 (FStar.UInt.ones @x0)) @x5))
                   ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(180,26-180,35)
                   (and
                    ;; def=FStar.UInt.fsti(274,18-274,58); use=FStar.UInt.fst(180,26-180,35)
                    (forall ((@x6 Term))
                     (! (implies
                       (HasType @x6 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
                       ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fst(180,26-180,35)
                       (or
                        label_4
                        ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fst(180,26-180,35)
                        (=
                         (FStar.UInt.nth @x0 (FStar.UInt.logand @x0 @x1 (FStar.UInt.ones @x0)) @x6)
                         (FStar.UInt.nth @x0 @x1 @x6))))
                      :qid @query.6))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(180,26-180,35)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 Prims.unit)
                        ;; def=FStar.UInt.fsti(275,17-275,22); use=FStar.UInt.fst(180,26-180,35)
                        (= (FStar.UInt.logand @x0 @x1 (FStar.UInt.ones @x0)) @x1))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(180,26-180,35)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(180,26-180,35)
                        (ApplyTT @x2 @x6)))
                      :qid @query.7))))
                  :qid @query.5)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logand_lemma_2, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let logand_lemma_2’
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
       (HasType @x0 Prims.pos)
       ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(180,26-180,63)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(180,20-180,21)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(180,26-180,63)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt.logand_lemma_2, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.is_subset_vec (Term Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Tm_abs_e3cc0ec3764c0b83f26fb828bcd17012 (Term Term Term) Term)
; i: Prims.nat -> Prims.GTot Prims.prop
(declare-fun Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6 () Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
; interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6
;;; Fact-ids: Name FStar.BitVector.is_subset_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(103,13-103,16); use=FStar.BitVector.fsti(103,9-103,17)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
     (and
      ;; def=FStar.BitVector.fsti(103,13-103,16); use=FStar.BitVector.fsti(103,9-103,17)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.BitVector_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
    :qid FStar.BitVector_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
  :named FStar.BitVector_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
; Equation for FStar.BitVector.is_subset_vec
;;; Fact-ids: Name FStar.BitVector.is_subset_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(102,4-102,17); use=FStar.BitVector.fsti(102,4-102,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.is_subset_vec @x0 @x1 @x2)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_e3cc0ec3764c0b83f26fb828bcd17012 @x0 @x2 @x1)))
    :pattern ((FStar.BitVector.is_subset_vec @x0 @x1 @x2))
    :qid defn_equation_FStar.BitVector.is_subset_vec))
  :named defn_equation_FStar.BitVector.is_subset_vec))
; Equation for FStar.BitVector.is_subset_vec
;;; Fact-ids: Name FStar.BitVector.is_subset_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(102,4-102,17); use=FStar.BitVector.fsti(102,4-102,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.BitVector.is_subset_vec @x0 @x1 @x2))
     ;; def=FStar.BitVector.fsti(103,2-103,68); use=FStar.BitVector.fsti(103,2-103,68)
     (forall ((@x3 Term))
      (! (implies
        (and
         (HasType @x3 Prims.nat)
         ;; def=FStar.BitVector.fsti(103,19-103,24); use=FStar.BitVector.fsti(103,19-103,24)
         (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x0))
         ;; def=FStar.BitVector.fsti(103,29-103,46); use=FStar.BitVector.fsti(103,29-103,46)
         (= (FStar.Seq.Base.index U_zero Prims.bool @x2 @x3) (BoxBool false)))
        ;; def=FStar.BitVector.fsti(103,51-103,68); use=FStar.BitVector.fsti(103,51-103,68)
        (= (FStar.Seq.Base.index U_zero Prims.bool @x1 @x3) (BoxBool false)))
       :qid equation_FStar.BitVector.is_subset_vec.1)))
    :pattern ((FStar.BitVector.is_subset_vec @x0 @x1 @x2))
    :qid equation_FStar.BitVector.is_subset_vec))
  :named equation_FStar.BitVector.is_subset_vec))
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
; interpretation_Tm_abs_e3cc0ec3764c0b83f26fb828bcd17012
;;; Fact-ids: Name FStar.BitVector.is_subset_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(103,2-103,68); use=FStar.BitVector.fsti(103,2-103,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_e3cc0ec3764c0b83f26fb828bcd17012 @x1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_LessThan @x0 @x1))
      (Prims.l_imp
       (Prims.b2t
        (Prims.op_Equality
         Prims.bool
         (FStar.Seq.Base.index U_zero Prims.bool @x2 @x0)
         (BoxBool false)))
       (Prims.b2t
        (Prims.op_Equality
         Prims.bool
         (FStar.Seq.Base.index U_zero Prims.bool @x3 @x0)
         (BoxBool false))))))
    :pattern ((ApplyTT (Tm_abs_e3cc0ec3764c0b83f26fb828bcd17012 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_e3cc0ec3764c0b83f26fb828bcd17012))
  :named interpretation_Tm_abs_e3cc0ec3764c0b83f26fb828bcd17012))
; kinding_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6
;;; Fact-ids: Name FStar.BitVector.is_subset_vec; Namespace FStar.BitVector
(assert
 (! (HasType Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6 (Tm_type U_zero))
  :named kinding_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.BitVector.is_subset_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(103,2-103,68); use=FStar.BitVector.fsti(103,2-103,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero Prims.nat (Tm_abs_e3cc0ec3764c0b83f26fb828bcd17012 @x0 @x1 @x2)))
     ;; def=FStar.BitVector.fsti(103,2-103,68); use=FStar.BitVector.fsti(103,2-103,68)
     (forall ((@x3 Term))
      (! (implies
        (and
         (HasType @x3 Prims.nat)
         ;; def=FStar.BitVector.fsti(103,19-103,24); use=FStar.BitVector.fsti(103,19-103,24)
         (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x0))
         ;; def=FStar.BitVector.fsti(103,29-103,46); use=FStar.BitVector.fsti(103,29-103,46)
         (= (FStar.Seq.Base.index U_zero Prims.bool @x1 @x3) (BoxBool false)))
        ;; def=FStar.BitVector.fsti(103,51-103,68); use=FStar.BitVector.fsti(103,51-103,68)
        (= (FStar.Seq.Base.index U_zero Prims.bool @x2 @x3) (BoxBool false)))
       :qid l_quant_interp_eb00bb549bccab7e30d3fa73f16f5164.1)))
    :pattern
     ((Valid (Prims.l_Forall U_zero Prims.nat (Tm_abs_e3cc0ec3764c0b83f26fb828bcd17012 @x0 @x1 @x2))))
    :qid l_quant_interp_eb00bb549bccab7e30d3fa73f16f5164))
  :named l_quant_interp_eb00bb549bccab7e30d3fa73f16f5164))
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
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
;;; Fact-ids: Name FStar.BitVector.is_subset_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(102,4-102,17); use=FStar.BitVector.fsti(102,4-102,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (FStar.BitVector.bv_t @x0)))
     (HasType (FStar.BitVector.is_subset_vec @x0 @x1 @x2) Prims.prop))
    :pattern ((FStar.BitVector.is_subset_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.is_subset_vec))
  :named typing_FStar.BitVector.is_subset_vec))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.squash @x0) (Tm_type U_zero)))
    :pattern ((Prims.squash @x0))
    :qid typing_Prims.squash))
  :named typing_Prims.squash))
; typing_Tm_abs_e3cc0ec3764c0b83f26fb828bcd17012
;;; Fact-ids: Name FStar.BitVector.is_subset_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(103,2-103,68); use=FStar.BitVector.fsti(103,2-103,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_e3cc0ec3764c0b83f26fb828bcd17012 @x0 @x1 @x2)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_e3cc0ec3764c0b83f26fb828bcd17012 @x0 @x1 @x2))
    :qid typing_Tm_abs_e3cc0ec3764c0b83f26fb828bcd17012))
  :named typing_Tm_abs_e3cc0ec3764c0b83f26fb828bcd17012))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.BitVector.bv_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos)
;     (a: FStar.BitVector.bv_t n)
;     (b: FStar.BitVector.bv_t n)
;     (_: Prims.squash (FStar.BitVector.is_subset_vec a b)).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: FStar.UInt.uint_t n).
;             FStar.UInt.from_vec a == any_result ==>
;             (forall (return_val: FStar.UInt.uint_t n).
;                 return_val == FStar.UInt.from_vec a ==>
;                 FStar.UInt.from_vec a == return_val ==> n > 0 ==> n >= 0))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.subset_vec_le_lemma’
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
   ;; def=FStar.UInt.fsti(357,0-358,78); use=FStar.UInt.fsti(357,0-358,78)
   (and
    ;; def=FStar.UInt.fsti(357,0-358,78); use=FStar.UInt.fsti(357,0-358,78)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.UInt.fsti(357,0-358,78); use=FStar.UInt.fsti(357,0-358,78)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(357,42-357,43)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(357,42-357,43)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(357,42-357,43)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.UInt.fsti(357,0-358,78); use=FStar.UInt.fsti(357,0-358,78)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.BitVector.bv_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(357,54-357,55)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(357,54-357,55)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(357,54-357,55)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.UInt.fsti(357,0-358,78); use=FStar.UInt.fsti(357,0-358,78)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BitVector.bv_t @x0))
        (HasType @x2 (FStar.BitVector.bv_t @x0))
        (HasType @x3 (Prims.squash (FStar.BitVector.is_subset_vec @x0 @x1 @x2))))
       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(358,49-358,77)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(358,49-358,77)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(357,42-357,43)
         (or
          label_3
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(358,49-358,77)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(358,49-358,77)
        (forall ((@x4 Term))
         (! (implies
           (and
            (HasType @x4 Prims.pos)
            ;; def=FStar.UInt.fsti(185,19-357,27); use=FStar.UInt.fsti(358,49-358,77)
            (= @x0 @x4))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(358,49-358,77)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 (FStar.UInt.uint_t @x0))
               ;; def=FStar.UInt.fsti(185,45-358,61); use=FStar.UInt.fsti(358,49-358,61)
               (= (FStar.UInt.from_vec @x0 @x1) @x5))
              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(358,49-358,77)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 (FStar.UInt.uint_t @x0))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(358,49-358,77)
                  (= @x6 (FStar.UInt.from_vec @x0 @x1))
                  ;; def=FStar.UInt.fsti(358,49-358,77); use=FStar.UInt.fsti(358,49-358,77)
                  (= (FStar.UInt.from_vec @x0 @x1) @x6)
                  ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(358,49-358,77)
                  (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(357,54-357,55)
                 (or
                  label_4
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(358,49-358,77)
                  (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.5)))
             :qid @query.4)))
          :qid @query.3))))
      :qid @query.2))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.subset_vec_le_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; n : Prims.pos (Prims.pos)
(declare-fun x_f26957a7e62b271a8736230b1e9c83c1_0 () Term)
; binder_x_f26957a7e62b271a8736230b1e9c83c1_0
;;; Fact-ids: 
(assert
 (! (HasType x_f26957a7e62b271a8736230b1e9c83c1_0 Prims.pos)
  :named binder_x_f26957a7e62b271a8736230b1e9c83c1_0))
; a : FStar.BitVector.bv_t n (FStar.BitVector.bv_t n)
(declare-fun x_258eefc28ab673d68ad6ce5649eeb6c6_1 () Term)
; binder_x_258eefc28ab673d68ad6ce5649eeb6c6_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_258eefc28ab673d68ad6ce5649eeb6c6_1
   (FStar.BitVector.bv_t x_f26957a7e62b271a8736230b1e9c83c1_0))
  :named binder_x_258eefc28ab673d68ad6ce5649eeb6c6_1))
; b : FStar.BitVector.bv_t n (FStar.BitVector.bv_t n)
(declare-fun x_258eefc28ab673d68ad6ce5649eeb6c6_2 () Term)
; binder_x_258eefc28ab673d68ad6ce5649eeb6c6_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_258eefc28ab673d68ad6ce5649eeb6c6_2
   (FStar.BitVector.bv_t x_f26957a7e62b271a8736230b1e9c83c1_0))
  :named binder_x_258eefc28ab673d68ad6ce5649eeb6c6_2))
; Uninterpreted function symbol for impure function
(declare-fun FStar.UInt.subset_vec_le_lemma (Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.UInt.subset_vec_le_lemma@tok () Term)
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
(declare-fun Tm_refine_93d7f53ddebab44edb19acc0a071cabd () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_93d7f53ddebab44edb19acc0a071cabd (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_93d7f53ddebab44edb19acc0a071cabd))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BitVector.fsti(111,60-111,85); use=FStar.UInt.fst(184,9-184,31)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_93d7f53ddebab44edb19acc0a071cabd)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThan (BoxInt 0) @x1))
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x1 x_f26957a7e62b271a8736230b1e9c83c1_0))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_93d7f53ddebab44edb19acc0a071cabd))
    :qid refinement_interpretation_Tm_refine_93d7f53ddebab44edb19acc0a071cabd))
  :named refinement_interpretation_Tm_refine_93d7f53ddebab44edb19acc0a071cabd))
; haseq for Tm_refine_93d7f53ddebab44edb19acc0a071cabd
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_93d7f53ddebab44edb19acc0a071cabd))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_93d7f53ddebab44edb19acc0a071cabd))
(declare-fun Tm_refine_347b07b156df390d1c3d704a51c65e80 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_347b07b156df390d1c3d704a51c65e80 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_347b07b156df390d1c3d704a51c65e80))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.UInt.fst(185,36-185,41)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_347b07b156df390d1c3d704a51c65e80)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) @x1))
      (BoxBool_proj_0
       (Prims.op_LessThanOrEqual
        @x1
        (FStar.Seq.Base.length U_zero Prims.bool x_258eefc28ab673d68ad6ce5649eeb6c6_1)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_347b07b156df390d1c3d704a51c65e80))
    :qid refinement_interpretation_Tm_refine_347b07b156df390d1c3d704a51c65e80))
  :named refinement_interpretation_Tm_refine_347b07b156df390d1c3d704a51c65e80))
; haseq for Tm_refine_347b07b156df390d1c3d704a51c65e80
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_347b07b156df390d1c3d704a51c65e80))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_347b07b156df390d1c3d704a51c65e80))
(declare-fun Tm_refine_c53e9fc93952195f8a7541d4bf4bc3c4 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_c53e9fc93952195f8a7541d4bf4bc3c4 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_c53e9fc93952195f8a7541d4bf4bc3c4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.UInt.fst(185,54-185,59)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_c53e9fc93952195f8a7541d4bf4bc3c4)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) @x1))
      (BoxBool_proj_0
       (Prims.op_LessThanOrEqual
        @x1
        (FStar.Seq.Base.length U_zero Prims.bool x_258eefc28ab673d68ad6ce5649eeb6c6_2)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_c53e9fc93952195f8a7541d4bf4bc3c4))
    :qid refinement_interpretation_Tm_refine_c53e9fc93952195f8a7541d4bf4bc3c4))
  :named refinement_interpretation_Tm_refine_c53e9fc93952195f8a7541d4bf4bc3c4))
; haseq for Tm_refine_c53e9fc93952195f8a7541d4bf4bc3c4
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_c53e9fc93952195f8a7541d4bf4bc3c4))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_c53e9fc93952195f8a7541d4bf4bc3c4))
(declare-fun Tm_refine_0c9ad9c02387175c205ae9b02847486b () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_0c9ad9c02387175c205ae9b02847486b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0c9ad9c02387175c205ae9b02847486b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(182,29-185,70); use=FStar.UInt.fst(185,8-185,27)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_0c9ad9c02387175c205ae9b02847486b)
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.BitVector.bv_t (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))))
      ;; def=FStar.UInt.fst(182,29-185,70); use=FStar.UInt.fst(185,8-185,27)
      ;; def=FStar.UInt.fst(182,29-185,70); use=FStar.UInt.fst(185,8-185,27)
      (or
       ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(185,8-185,27)
       (Valid
        ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(185,8-185,27)
        (Prims.precedes
         U_zero
         U_zero
         Prims.pos
         Prims.pos
         (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))
         x_f26957a7e62b271a8736230b1e9c83c1_0))
       ;; def=FStar.UInt.fst(182,29-185,70); use=FStar.UInt.fst(185,8-185,27)
       (and
        ;; def=FStar.UInt.fst(182,29-182,30); use=FStar.UInt.fst(185,8-185,27)
        (Valid
         ;; def=FStar.UInt.fst(182,29-182,30); use=FStar.UInt.fst(185,8-185,27)
         (Prims.op_Equals_Equals_Equals
          U_zero
          Prims.pos
          Prims.pos
          (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))
          x_f26957a7e62b271a8736230b1e9c83c1_0))
        ;; def=FStar.UInt.fst(182,31-185,70); use=FStar.UInt.fst(185,8-185,27)
        (or
         ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(185,8-185,27)
         (Valid
          ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(185,8-185,27)
          (Prims.precedes
           U_zero
           U_zero
           (FStar.BitVector.bv_t
            (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
           (FStar.BitVector.bv_t x_f26957a7e62b271a8736230b1e9c83c1_0)
           (FStar.Seq.Base.slice
            U_zero
            Prims.bool
            x_258eefc28ab673d68ad6ce5649eeb6c6_1
            (BoxInt 0)
            (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
           x_258eefc28ab673d68ad6ce5649eeb6c6_1))
         ;; def=FStar.UInt.fst(182,31-185,70); use=FStar.UInt.fst(185,8-185,27)
         (and
          ;; def=FStar.UInt.fst(182,31-182,32); use=FStar.UInt.fst(185,8-185,27)
          (Valid
           ;; def=FStar.UInt.fst(182,31-182,32); use=FStar.UInt.fst(185,8-185,27)
           (Prims.op_Equals_Equals_Equals
            U_zero
            (FStar.BitVector.bv_t
             (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
            (FStar.BitVector.bv_t x_f26957a7e62b271a8736230b1e9c83c1_0)
            (FStar.Seq.Base.slice
             U_zero
             Prims.bool
             x_258eefc28ab673d68ad6ce5649eeb6c6_1
             (BoxInt 0)
             (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
            x_258eefc28ab673d68ad6ce5649eeb6c6_1))
          ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(185,8-185,27)
          (Valid
           ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(185,8-185,27)
           (Prims.precedes
            U_zero
            U_zero
            (FStar.BitVector.bv_t
             (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
            (FStar.BitVector.bv_t x_f26957a7e62b271a8736230b1e9c83c1_0)
            @x1
            x_258eefc28ab673d68ad6ce5649eeb6c6_2))))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_0c9ad9c02387175c205ae9b02847486b))
    :qid refinement_interpretation_Tm_refine_0c9ad9c02387175c205ae9b02847486b))
  :named refinement_interpretation_Tm_refine_0c9ad9c02387175c205ae9b02847486b))
; haseq for Tm_refine_0c9ad9c02387175c205ae9b02847486b
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0c9ad9c02387175c205ae9b02847486b))
   (Valid
    (Prims.hasEq
     U_zero
     (FStar.BitVector.bv_t (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))))))
  :named haseqTm_refine_0c9ad9c02387175c205ae9b02847486b))
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   FStar.BitVector.is_subset_vec a b /\
;   (forall (pure_result: Prims.unit).
;       FStar.UInt.from_vec a <= FStar.UInt.from_vec b ==> p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (n == 1 ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(n = 1) ==>
;         (forall (b: Prims.int).
;             n == b ==>
;             n - 1 >= 0 /\ 0 < n - 1 && n - 1 <= n /\
;             (forall (return_val: j: Prims.nat{0 < j && j <= n}).
;                 return_val == n - 1 ==>
;                 FStar.BitVector.is_subset_vec a b /\
;                 (forall (pure_result: Prims.unit).
;                     (match n with
;                       | 1 -> Prims.l_True
;                       | _ ->
;                         FStar.BitVector.is_subset_vec (FStar.Seq.Base.slice a 0 (n - 1))
;                           (FStar.Seq.Base.slice b 0 (n - 1))) ==>
;                     n - 1 > 0 /\
;                     (forall (return_val: Prims.pos).
;                         return_val == n - 1 ==>
;                         n - 1 >= 0 /\ 0 <= n - 1 && n - 1 <= FStar.Seq.Base.length a /\
;                         (forall (return_val: j: Prims.nat{0 <= j && j <= FStar.Seq.Base.length a}).
;                             return_val == n - 1 ==>
;                             (forall (any_result: FStar.Seq.Base.seq Prims.bool).
;                                 FStar.Seq.Base.slice a 0 (n - 1) == any_result ==>
;                                 FStar.Seq.Base.length (FStar.Seq.Base.slice a 0 (n - 1)) = n - 1 /\
;                                 (forall (return_val: FStar.BitVector.bv_t (n - 1)).
;                                     return_val == FStar.Seq.Base.slice a 0 (n - 1) ==>
;                                     FStar.Seq.Base.slice a 0 (n - 1) == return_val ==>
;                                     n - 1 >= 0 /\ 0 <= n - 1 && n - 1 <= FStar.Seq.Base.length b /\
;                                     (forall (return_val:
;                                         j: Prims.nat{0 <= j && j <= FStar.Seq.Base.length b}).
;                                         return_val == n - 1 ==>
;                                         (forall (any_result: FStar.Seq.Base.seq Prims.bool).
;                                             FStar.Seq.Base.slice b 0 (n - 1) == any_result ==>
;                                             FStar.Seq.Base.length (FStar.Seq.Base.slice b 0 (n - 1)) =
;                                             n - 1 /\
;                                             (n - 1 << n \/
;                                               n - 1 === n /\
;                                               (FStar.Seq.Base.slice a 0 (n - 1) << a \/
;                                                 FStar.Seq.Base.slice a 0 (n - 1) === a /\
;                                                 FStar.Seq.Base.slice b 0 (n - 1) << b)) /\
;                                             (forall (return_val:
;                                                 b:
;                                                 FStar.BitVector.bv_t (n - 1)
;                                                   { n - 1 << n \/
;                                                     n - 1 === n /\
;                                                     (FStar.Seq.Base.slice a 0 (n - 1) << a \/
;                                                       FStar.Seq.Base.slice a 0 (n - 1) === a /\
;                                                       b << b) }).
;                                                 return_val == FStar.Seq.Base.slice b 0 (n - 1) ==>
;                                                 FStar.Seq.Base.slice b 0 (n - 1) == return_val ==>
;                                                 FStar.BitVector.is_subset_vec (FStar.Seq.Base.slice a
;                                                       0
;                                                       (n - 1))
;                                                   (FStar.Seq.Base.slice b 0 (n - 1)) /\
;                                                 (forall (pure_result: Prims.unit).
;                                                     FStar.UInt.from_vec (FStar.Seq.Base.slice a
;                                                           0
;                                                           (n - 1)) <=
;                                                     FStar.UInt.from_vec (FStar.Seq.Base.slice b
;                                                           0
;                                                           (n - 1)) ==>
;                                                     k pure_result)))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec subset_vec_le_lemma’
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
   ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(182,37-185,70)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=FStar.UInt.fsti(358,18-358,38); use=FStar.UInt.fst(182,37-185,70)
       (Valid
        ;; def=FStar.UInt.fsti(358,18-358,38); use=FStar.UInt.fst(182,37-185,70)
        (FStar.BitVector.is_subset_vec
         x_f26957a7e62b271a8736230b1e9c83c1_0
         x_258eefc28ab673d68ad6ce5649eeb6c6_1
         x_258eefc28ab673d68ad6ce5649eeb6c6_2))
       ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(182,37-185,70)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.UInt.fsti(358,49-358,77); use=FStar.UInt.fst(182,37-185,70)
           (or
            label_2
            ;; def=FStar.UInt.fsti(358,49-358,77); use=FStar.UInt.fst(182,37-185,70)
            (<=
             (BoxInt_proj_0
              (FStar.UInt.from_vec
               x_f26957a7e62b271a8736230b1e9c83c1_0
               x_258eefc28ab673d68ad6ce5649eeb6c6_1))
             (BoxInt_proj_0
              (FStar.UInt.from_vec
               x_f26957a7e62b271a8736230b1e9c83c1_0
               x_258eefc28ab673d68ad6ce5649eeb6c6_2)))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(182,37-185,70)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(182,37-185,70)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(182,37-185,70)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(182,37-185,70)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(182,37-185,70)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.UInt.fst(182,37-185,70)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.UInt.fst(182,37-185,70)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.UInt.fst(182,37-185,70)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(182,37-185,70)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.UInt.fst(182,37-185,70)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.UInt.fst(182,37-185,70)
         (and
          (implies
           ;; def=FStar.UInt.fst(182,29-183,5); use=FStar.UInt.fst(182,43-183,5)
           (= x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(182,37-185,70)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(182,37-185,70)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.UInt.fst(182,37-185,70)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.UInt.fst(182,37-185,70)
           (not
            ;; def=FStar.UInt.fst(182,29-183,5); use=FStar.UInt.fst(182,43-183,5)
            (= x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.UInt.fst(182,37-185,70)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.int)
               ;; def=FStar.UInt.fst(182,29-184,5); use=FStar.UInt.fst(182,43-184,5)
               (= x_f26957a7e62b271a8736230b1e9c83c1_0 @x2))
              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(182,37-185,70)
              (and
               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(184,41-184,46)
               (or
                label_3
                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(184,41-184,46)
                (>=
                 (BoxInt_proj_0
                  (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
                 (BoxInt_proj_0 (BoxInt 0))))
               ;; def=FStar.UInt.fst(184,41-184,46); use=FStar.UInt.fst(184,41-184,46)
               (or
                label_4
                (BoxBool_proj_0
                 (Prims.op_LessThan
                  (BoxInt 0)
                  (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))))
               ;; def=FStar.UInt.fst(184,41-184,46); use=FStar.UInt.fst(184,41-184,46)
               (or
                label_5
                (BoxBool_proj_0
                 (Prims.op_LessThanOrEqual
                  (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))
                  x_f26957a7e62b271a8736230b1e9c83c1_0)))
               ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(182,37-185,70)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 Tm_refine_93d7f53ddebab44edb19acc0a071cabd)
                   ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(182,37-185,70)
                   (= @x3 (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))))
                  ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(184,9-184,31)
                  (and
                   ;; def=FStar.BitVector.fsti(112,22-112,39); use=FStar.UInt.fst(184,9-184,31)
                   (or
                    label_6
                    ;; def=FStar.BitVector.fsti(112,22-112,39); use=FStar.UInt.fst(184,9-184,31)
                    (Valid
                     ;; def=FStar.BitVector.fsti(112,22-112,39); use=FStar.UInt.fst(184,9-184,31)
                     (FStar.BitVector.is_subset_vec
                      x_f26957a7e62b271a8736230b1e9c83c1_0
                      x_258eefc28ab673d68ad6ce5649eeb6c6_1
                      x_258eefc28ab673d68ad6ce5649eeb6c6_2)))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(184,9-184,31)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Prims.unit)
                       (let ((@lb5 x_f26957a7e62b271a8736230b1e9c83c1_0))
                        (implies
                         (not (= @lb5 (BoxInt 1)))
                         ;; def=FStar.BitVector.fsti(116,17-116,67); use=FStar.UInt.fst(184,9-184,31)
                         (Valid
                          ;; def=FStar.BitVector.fsti(116,17-116,67); use=FStar.UInt.fst(184,9-184,31)
                          (FStar.BitVector.is_subset_vec
                           (Prims.op_Subtraction
                            (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))
                            (BoxInt 0))
                           (FStar.Seq.Base.slice
                            U_zero
                            Prims.bool
                            x_258eefc28ab673d68ad6ce5649eeb6c6_1
                            (BoxInt 0)
                            (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
                           (FStar.Seq.Base.slice
                            U_zero
                            Prims.bool
                            x_258eefc28ab673d68ad6ce5649eeb6c6_2
                            (BoxInt 0)
                            (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))))))))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(182,37-185,70)
                      (and
                       ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(185,29-185,34)
                       (or
                        label_7
                        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(185,29-185,34)
                        (>
                         (BoxInt_proj_0
                          (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
                         (BoxInt_proj_0 (BoxInt 0))))
                       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(182,37-185,70)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 Prims.pos)
                           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(182,37-185,70)
                           (=
                            @x5
                            (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))))
                          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(182,37-185,70)
                          (and
                           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(185,46-185,51)
                           (or
                            label_8
                            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(185,46-185,51)
                            (>=
                             (BoxInt_proj_0
                              (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))
                             (BoxInt_proj_0 (BoxInt 0))))
                           ;; def=FStar.UInt.fst(185,46-185,51); use=FStar.UInt.fst(185,46-185,51)
                           (or
                            label_9
                            (BoxBool_proj_0
                             (Prims.op_LessThanOrEqual
                              (BoxInt 0)
                              (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1)))))
                           ;; def=FStar.UInt.fst(185,46-185,51); use=FStar.UInt.fst(185,46-185,51)
                           (or
                            label_10
                            (BoxBool_proj_0
                             (Prims.op_LessThanOrEqual
                              (Prims.op_Subtraction x_f26957a7e62b271a8736230b1e9c83c1_0 (BoxInt 1))
                              (FStar.Seq.Base.length
                               U_zero
                               Prims.bool
                               x_258eefc28ab673d68ad6ce5649eeb6c6_1))))
                           ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(182,37-185,70)
                           (forall ((@x6 Term))
                            (! (implies
                              (and
                               (HasType @x6 Tm_refine_347b07b156df390d1c3d704a51c65e80)
                               ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(182,37-185,70)
                               (=
                                @x6
                                (Prims.op_Subtraction
                                 x_f26957a7e62b271a8736230b1e9c83c1_0
                                 (BoxInt 1))))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(182,37-185,70)
                              (forall ((@x7 Term))
                               (! (implies
                                 (and
                                  (HasType @x7 (FStar.Seq.Base.seq U_zero Prims.bool))
                                  ;; def=FStar.UInt.fsti(357,37-357,43); use=FStar.UInt.fst(182,37-185,70)
                                  (=
                                   (FStar.Seq.Base.slice
                                    U_zero
                                    Prims.bool
                                    x_258eefc28ab673d68ad6ce5649eeb6c6_1
                                    (BoxInt 0)
                                    (Prims.op_Subtraction
                                     x_f26957a7e62b271a8736230b1e9c83c1_0
                                     (BoxInt 1)))
                                   @x7))
                                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(182,37-185,70)
                                 (and
                                  ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt.fst(185,35-185,52)
                                  (or
                                   label_11
                                   ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt.fst(185,35-185,52)
                                   (=
                                    (FStar.Seq.Base.length
                                     U_zero
                                     Prims.bool
                                     (FStar.Seq.Base.slice
                                      U_zero
                                      Prims.bool
                                      x_258eefc28ab673d68ad6ce5649eeb6c6_1
                                      (BoxInt 0)
                                      (Prims.op_Subtraction
                                       x_f26957a7e62b271a8736230b1e9c83c1_0
                                       (BoxInt 1))))
                                    (Prims.op_Subtraction
                                     x_f26957a7e62b271a8736230b1e9c83c1_0
                                     (BoxInt 1))))
                                  ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(182,37-185,70)
                                  (forall ((@x8 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x8
                                       (FStar.BitVector.bv_t
                                        (Prims.op_Subtraction
                                         x_f26957a7e62b271a8736230b1e9c83c1_0
                                         (BoxInt 1))))
                                      ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(182,37-185,70)
                                      (=
                                       @x8
                                       (FStar.Seq.Base.slice
                                        U_zero
                                        Prims.bool
                                        x_258eefc28ab673d68ad6ce5649eeb6c6_1
                                        (BoxInt 0)
                                        (Prims.op_Subtraction
                                         x_f26957a7e62b271a8736230b1e9c83c1_0
                                         (BoxInt 1))))
                                      ;; def=FStar.UInt.fsti(357,35-357,36); use=FStar.UInt.fst(182,37-185,70)
                                      (=
                                       (FStar.Seq.Base.slice
                                        U_zero
                                        Prims.bool
                                        x_258eefc28ab673d68ad6ce5649eeb6c6_1
                                        (BoxInt 0)
                                        (Prims.op_Subtraction
                                         x_f26957a7e62b271a8736230b1e9c83c1_0
                                         (BoxInt 1)))
                                       @x8))
                                     ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(182,37-185,70)
                                     (and
                                      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(185,64-185,69)
                                      (or
                                       label_12
                                       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(185,64-185,69)
                                       (>=
                                        (BoxInt_proj_0
                                         (Prims.op_Subtraction
                                          x_f26957a7e62b271a8736230b1e9c83c1_0
                                          (BoxInt 1)))
                                        (BoxInt_proj_0 (BoxInt 0))))
                                      ;; def=FStar.UInt.fst(185,64-185,69); use=FStar.UInt.fst(185,64-185,69)
                                      (or
                                       label_13
                                       (BoxBool_proj_0
                                        (Prims.op_LessThanOrEqual
                                         (BoxInt 0)
                                         (Prims.op_Subtraction
                                          x_f26957a7e62b271a8736230b1e9c83c1_0
                                          (BoxInt 1)))))
                                      ;; def=FStar.UInt.fst(185,64-185,69); use=FStar.UInt.fst(185,64-185,69)
                                      (or
                                       label_14
                                       (BoxBool_proj_0
                                        (Prims.op_LessThanOrEqual
                                         (Prims.op_Subtraction
                                          x_f26957a7e62b271a8736230b1e9c83c1_0
                                          (BoxInt 1))
                                         (FStar.Seq.Base.length
                                          U_zero
                                          Prims.bool
                                          x_258eefc28ab673d68ad6ce5649eeb6c6_2))))
                                      ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(182,37-185,70)
                                      (forall ((@x9 Term))
                                       (! (implies
                                         (and
                                          (HasType @x9 Tm_refine_c53e9fc93952195f8a7541d4bf4bc3c4)
                                          ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(182,37-185,70)
                                          (=
                                           @x9
                                           (Prims.op_Subtraction
                                            x_f26957a7e62b271a8736230b1e9c83c1_0
                                            (BoxInt 1))))
                                         ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(182,37-185,70)
                                         (forall ((@x10 Term))
                                          (! (implies
                                            (and
                                             (HasType @x10 (FStar.Seq.Base.seq U_zero Prims.bool))
                                             ;; def=FStar.UInt.fst(182,29-185,70); use=FStar.UInt.fst(182,37-185,70)
                                             (=
                                              (FStar.Seq.Base.slice
                                               U_zero
                                               Prims.bool
                                               x_258eefc28ab673d68ad6ce5649eeb6c6_2
                                               (BoxInt 0)
                                               (Prims.op_Subtraction
                                                x_f26957a7e62b271a8736230b1e9c83c1_0
                                                (BoxInt 1)))
                                              @x10))
                                            ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(182,37-185,70)
                                            (and
                                             ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt.fst(185,53-185,70)
                                             (or
                                              label_15
                                              ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.UInt.fst(185,53-185,70)
                                              (=
                                               (FStar.Seq.Base.length
                                                U_zero
                                                Prims.bool
                                                (FStar.Seq.Base.slice
                                                 U_zero
                                                 Prims.bool
                                                 x_258eefc28ab673d68ad6ce5649eeb6c6_2
                                                 (BoxInt 0)
                                                 (Prims.op_Subtraction
                                                  x_f26957a7e62b271a8736230b1e9c83c1_0
                                                  (BoxInt 1))))
                                               (Prims.op_Subtraction
                                                x_f26957a7e62b271a8736230b1e9c83c1_0
                                                (BoxInt 1))))
                                             ;; def=FStar.UInt.fst(182,29-185,70); use=FStar.UInt.fst(185,53-185,70)
                                             (or
                                              label_16
                                              ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(185,53-185,70)
                                              (Valid
                                               ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(185,53-185,70)
                                               (Prims.precedes
                                                U_zero
                                                U_zero
                                                Prims.pos
                                                Prims.pos
                                                (Prims.op_Subtraction
                                                 x_f26957a7e62b271a8736230b1e9c83c1_0
                                                 (BoxInt 1))
                                                x_f26957a7e62b271a8736230b1e9c83c1_0))
                                              ;; def=FStar.UInt.fst(182,29-185,70); use=FStar.UInt.fst(185,53-185,70)
                                              (and
                                               ;; def=FStar.UInt.fst(182,29-182,30); use=FStar.UInt.fst(185,53-185,70)
                                               (Valid
                                                ;; def=FStar.UInt.fst(182,29-182,30); use=FStar.UInt.fst(185,53-185,70)
                                                (Prims.op_Equals_Equals_Equals
                                                 U_zero
                                                 Prims.pos
                                                 Prims.pos
                                                 (Prims.op_Subtraction
                                                  x_f26957a7e62b271a8736230b1e9c83c1_0
                                                  (BoxInt 1))
                                                 x_f26957a7e62b271a8736230b1e9c83c1_0))
                                               ;; def=FStar.UInt.fst(182,31-185,70); use=FStar.UInt.fst(185,53-185,70)
                                               (or
                                                ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(185,53-185,70)
                                                (Valid
                                                 ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(185,53-185,70)
                                                 (Prims.precedes
                                                  U_zero
                                                  U_zero
                                                  (FStar.BitVector.bv_t
                                                   (Prims.op_Subtraction
                                                    x_f26957a7e62b271a8736230b1e9c83c1_0
                                                    (BoxInt 1)))
                                                  (FStar.BitVector.bv_t
                                                   x_f26957a7e62b271a8736230b1e9c83c1_0)
                                                  (FStar.Seq.Base.slice
                                                   U_zero
                                                   Prims.bool
                                                   x_258eefc28ab673d68ad6ce5649eeb6c6_1
                                                   (BoxInt 0)
                                                   (Prims.op_Subtraction
                                                    x_f26957a7e62b271a8736230b1e9c83c1_0
                                                    (BoxInt 1)))
                                                  x_258eefc28ab673d68ad6ce5649eeb6c6_1))
                                                ;; def=FStar.UInt.fst(182,31-185,70); use=FStar.UInt.fst(185,53-185,70)
                                                (and
                                                 ;; def=FStar.UInt.fst(182,31-182,32); use=FStar.UInt.fst(185,53-185,70)
                                                 (Valid
                                                  ;; def=FStar.UInt.fst(182,31-182,32); use=FStar.UInt.fst(185,53-185,70)
                                                  (Prims.op_Equals_Equals_Equals
                                                   U_zero
                                                   (FStar.BitVector.bv_t
                                                    (Prims.op_Subtraction
                                                     x_f26957a7e62b271a8736230b1e9c83c1_0
                                                     (BoxInt 1)))
                                                   (FStar.BitVector.bv_t
                                                    x_f26957a7e62b271a8736230b1e9c83c1_0)
                                                   (FStar.Seq.Base.slice
                                                    U_zero
                                                    Prims.bool
                                                    x_258eefc28ab673d68ad6ce5649eeb6c6_1
                                                    (BoxInt 0)
                                                    (Prims.op_Subtraction
                                                     x_f26957a7e62b271a8736230b1e9c83c1_0
                                                     (BoxInt 1)))
                                                   x_258eefc28ab673d68ad6ce5649eeb6c6_1))
                                                 ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(185,53-185,70)
                                                 (Valid
                                                  ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(185,53-185,70)
                                                  (Prims.precedes
                                                   U_zero
                                                   U_zero
                                                   (FStar.BitVector.bv_t
                                                    (Prims.op_Subtraction
                                                     x_f26957a7e62b271a8736230b1e9c83c1_0
                                                     (BoxInt 1)))
                                                   (FStar.BitVector.bv_t
                                                    x_f26957a7e62b271a8736230b1e9c83c1_0)
                                                   (FStar.Seq.Base.slice
                                                    U_zero
                                                    Prims.bool
                                                    x_258eefc28ab673d68ad6ce5649eeb6c6_2
                                                    (BoxInt 0)
                                                    (Prims.op_Subtraction
                                                     x_f26957a7e62b271a8736230b1e9c83c1_0
                                                     (BoxInt 1)))
                                                   x_258eefc28ab673d68ad6ce5649eeb6c6_2))))))
                                             ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(182,37-185,70)
                                             (forall ((@x11 Term))
                                              (! (implies
                                                (and
                                                 (HasType
                                                  @x11
                                                  Tm_refine_0c9ad9c02387175c205ae9b02847486b)
                                                 ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(182,37-185,70)
                                                 (=
                                                  @x11
                                                  (FStar.Seq.Base.slice
                                                   U_zero
                                                   Prims.bool
                                                   x_258eefc28ab673d68ad6ce5649eeb6c6_2
                                                   (BoxInt 0)
                                                   (Prims.op_Subtraction
                                                    x_f26957a7e62b271a8736230b1e9c83c1_0
                                                    (BoxInt 1))))
                                                 ;; def=FStar.UInt.fsti(357,47-357,48); use=FStar.UInt.fst(182,37-185,70)
                                                 (=
                                                  (FStar.Seq.Base.slice
                                                   U_zero
                                                   Prims.bool
                                                   x_258eefc28ab673d68ad6ce5649eeb6c6_2
                                                   (BoxInt 0)
                                                   (Prims.op_Subtraction
                                                    x_f26957a7e62b271a8736230b1e9c83c1_0
                                                    (BoxInt 1)))
                                                  @x11))
                                                ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(185,8-185,27)
                                                (and
                                                 ;; def=FStar.UInt.fsti(358,18-358,38); use=FStar.UInt.fst(185,8-185,27)
                                                 (or
                                                  label_17
                                                  ;; def=FStar.UInt.fsti(358,18-358,38); use=FStar.UInt.fst(185,8-185,27)
                                                  (Valid
                                                   ;; def=FStar.UInt.fsti(358,18-358,38); use=FStar.UInt.fst(185,8-185,27)
                                                   (FStar.BitVector.is_subset_vec
                                                    (Prims.op_Subtraction
                                                     x_f26957a7e62b271a8736230b1e9c83c1_0
                                                     (BoxInt 1))
                                                    (FStar.Seq.Base.slice
                                                     U_zero
                                                     Prims.bool
                                                     x_258eefc28ab673d68ad6ce5649eeb6c6_1
                                                     (BoxInt 0)
                                                     (Prims.op_Subtraction
                                                      x_f26957a7e62b271a8736230b1e9c83c1_0
                                                      (BoxInt 1)))
                                                    (FStar.Seq.Base.slice
                                                     U_zero
                                                     Prims.bool
                                                     x_258eefc28ab673d68ad6ce5649eeb6c6_2
                                                     (BoxInt 0)
                                                     (Prims.op_Subtraction
                                                      x_f26957a7e62b271a8736230b1e9c83c1_0
                                                      (BoxInt 1))))))
                                                 ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(185,8-185,27)
                                                 (forall ((@x12 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x12 Prims.unit)
                                                     ;; def=FStar.UInt.fsti(358,49-358,77); use=FStar.UInt.fst(185,8-185,27)
                                                     (<=
                                                      (BoxInt_proj_0
                                                       (FStar.UInt.from_vec
                                                        (Prims.op_Subtraction
                                                         x_f26957a7e62b271a8736230b1e9c83c1_0
                                                         (BoxInt 1))
                                                        (FStar.Seq.Base.slice
                                                         U_zero
                                                         Prims.bool
                                                         x_258eefc28ab673d68ad6ce5649eeb6c6_1
                                                         (BoxInt 0)
                                                         (Prims.op_Subtraction
                                                          x_f26957a7e62b271a8736230b1e9c83c1_0
                                                          (BoxInt 1)))))
                                                      (BoxInt_proj_0
                                                       (FStar.UInt.from_vec
                                                        (Prims.op_Subtraction
                                                         x_f26957a7e62b271a8736230b1e9c83c1_0
                                                         (BoxInt 1))
                                                        (FStar.Seq.Base.slice
                                                         U_zero
                                                         Prims.bool
                                                         x_258eefc28ab673d68ad6ce5649eeb6c6_2
                                                         (BoxInt 0)
                                                         (Prims.op_Subtraction
                                                          x_f26957a7e62b271a8736230b1e9c83c1_0
                                                          (BoxInt 1)))))))
                                                    ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(185,8-185,27)
                                                    (Valid
                                                     ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(185,8-185,27)
                                                     (ApplyTT @x1 @x12)))
                                                   :qid @query.15))))
                                               :qid @query.14))))
                                           :qid @query.13)))
                                        :qid @query.12))))
                                    :qid @query.11))))
                                :qid @query.10)))
                             :qid @query.9))))
                         :qid @query.8))))
                     :qid @query.7))))
                 :qid @query.6))))
             :qid @query.5)))))
        :qid @query.2)))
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

; QUERY ID: (FStar.UInt.subset_vec_le_lemma, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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
(declare-fun Tm_refine_9fb698ad39329945d17d54c0c33c391b (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(182,29-185,70); use=FStar.UInt.fst(182,29-185,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_9fb698ad39329945d17d54c0c33c391b @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_9fb698ad39329945d17d54c0c33c391b @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9fb698ad39329945d17d54c0c33c391b))
  :named refinement_kinding_Tm_refine_9fb698ad39329945d17d54c0c33c391b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(182,29-185,70); use=FStar.UInt.fst(182,29-185,70)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9fb698ad39329945d17d54c0c33c391b @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.BitVector.bv_t @x2))
      ;; def=FStar.UInt.fst(182,29-185,70); use=FStar.UInt.fst(182,29-185,70)
      ;; def=FStar.UInt.fst(182,29-185,70); use=FStar.UInt.fst(182,29-185,70)
      (or
       ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(182,37-185,70)
       (Valid
        ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(182,37-185,70)
        (Prims.precedes U_zero U_zero Prims.pos Prims.pos @x2 @x3))
       ;; def=FStar.UInt.fst(182,29-185,70); use=FStar.UInt.fst(182,29-185,70)
       (and
        ;; def=FStar.UInt.fst(182,29-182,30); use=FStar.UInt.fst(182,29-182,30)
        (Valid
         ;; def=FStar.UInt.fst(182,29-182,30); use=FStar.UInt.fst(182,29-182,30)
         (Prims.op_Equals_Equals_Equals U_zero Prims.pos Prims.pos @x2 @x3))
        ;; def=FStar.UInt.fst(182,31-185,70); use=FStar.UInt.fst(182,31-185,70)
        (or
         ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(182,37-185,70)
         (Valid
          ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(182,37-185,70)
          (Prims.precedes
           U_zero
           U_zero
           (FStar.BitVector.bv_t @x2)
           (FStar.BitVector.bv_t @x3)
           @x4
           @x5))
         ;; def=FStar.UInt.fst(182,31-185,70); use=FStar.UInt.fst(182,31-185,70)
         (and
          ;; def=FStar.UInt.fst(182,31-182,32); use=FStar.UInt.fst(182,31-182,32)
          (Valid
           ;; def=FStar.UInt.fst(182,31-182,32); use=FStar.UInt.fst(182,31-182,32)
           (Prims.op_Equals_Equals_Equals
            U_zero
            (FStar.BitVector.bv_t @x2)
            (FStar.BitVector.bv_t @x3)
            @x4
            @x5))
          ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(182,37-185,70)
          (Valid
           ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(182,37-185,70)
           (Prims.precedes
            U_zero
            U_zero
            (FStar.BitVector.bv_t @x2)
            (FStar.BitVector.bv_t @x3)
            @x1
            @x6))))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_9fb698ad39329945d17d54c0c33c391b @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_9fb698ad39329945d17d54c0c33c391b))
  :named refinement_interpretation_Tm_refine_9fb698ad39329945d17d54c0c33c391b))
; haseq for Tm_refine_9fb698ad39329945d17d54c0c33c391b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(182,29-185,70); use=FStar.UInt.fst(182,29-185,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9fb698ad39329945d17d54c0c33c391b @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero (FStar.BitVector.bv_t @x0))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_9fb698ad39329945d17d54c0c33c391b @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_9fb698ad39329945d17d54c0c33c391b))
  :named haseqTm_refine_9fb698ad39329945d17d54c0c33c391b))
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.BitVector.bv_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos) (a: FStar.BitVector.bv_t n) (b: FStar.BitVector.bv_t n).
;     (forall (n: Prims.pos).
;         (n > 0 ==> n >= 0) /\
;         (forall (a: FStar.BitVector.bv_t n).
;             (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;             (n > 0 ==> n >= 0) /\
;             (forall (b: FStar.BitVector.bv_t n).
;                 ~(n << n) ==>
;                 n === n ==>
;                 (n > 0 ==> n >= 0) /\
;                 (forall (any_result: Prims.pos).
;                     n == any_result ==>
;                     (forall (any_result: Type0).
;                         FStar.BitVector.bv_t n == any_result ==> n > 0 ==> n >= 0)) /\
;                 (~(a << a) ==>
;                   (n > 0 ==> n >= 0) /\
;                   (forall (any_result: Prims.pos).
;                       n == any_result ==>
;                       (forall (any_result: Type0).
;                           FStar.BitVector.bv_t n == any_result ==> n > 0 ==> n >= 0)) /\
;                   (a === a ==>
;                     (n > 0 ==> n >= 0) /\
;                     (forall (any_result: Prims.pos).
;                         n == any_result ==>
;                         (forall (any_result: Type0).
;                             FStar.BitVector.bv_t n == any_result ==> n > 0 ==> n >= 0))))))) /\
;     (forall (n: Prims.pos)
;         (a: FStar.BitVector.bv_t n)
;         (b: FStar.BitVector.bv_t n {n << n \/ n === n /\ (a << a \/ a === a /\ b << b)})
;         (_: Prims.squash (FStar.BitVector.is_subset_vec a b)).
;         (* - Could not prove post-condition *)
;         (n > 0 ==> n >= 0) /\
;         (forall (any_result: Prims.pos).
;             n == any_result ==>
;             (forall (any_result: FStar.UInt.uint_t n).
;                 FStar.UInt.from_vec a == any_result ==>
;                 (forall (return_val: FStar.UInt.uint_t n).
;                     return_val == FStar.UInt.from_vec a ==>
;                     FStar.UInt.from_vec a == return_val ==> n > 0 ==> n >= 0)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec subset_vec_le_lemma’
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
   ;; def=FStar.UInt.fst(182,0-185,70); use=FStar.UInt.fst(182,0-185,70)
   (and
    ;; def=FStar.UInt.fst(182,0-185,70); use=FStar.UInt.fst(182,0-185,70)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.UInt.fst(182,0-185,70); use=FStar.UInt.fst(182,0-185,70)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(182,37-185,70)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(182,29-182,30)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(182,37-185,70)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.UInt.fst(182,0-185,70); use=FStar.UInt.fst(182,0-185,70)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.BitVector.bv_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(182,37-185,70)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(182,29-182,30)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(182,37-185,70)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.UInt.fst(182,0-185,70); use=FStar.UInt.fst(182,0-185,70)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.BitVector.bv_t @x0))
        (HasType @x2 (FStar.BitVector.bv_t @x0)))
       ;; def=FStar.UInt.fst(182,0-185,70); use=FStar.UInt.fst(182,0-185,70)
       (and
        ;; def=FStar.UInt.fst(182,0-185,70); use=FStar.UInt.fst(182,0-185,70)
        (forall ((@x3 Term))
         (! (implies
           (HasType @x3 Prims.pos)
           ;; def=FStar.UInt.fst(182,0-185,70); use=FStar.UInt.fst(182,0-185,70)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(182,8-185,70)
             (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(357,42-357,43)
             (or
              label_3
              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(182,8-185,70)
              (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.UInt.fst(182,0-185,70); use=FStar.UInt.fst(182,0-185,70)
            (forall ((@x4 Term))
             (! (implies
               (HasType @x4 (FStar.BitVector.bv_t @x3))
               ;; def=FStar.UInt.fst(182,8-185,70); use=FStar.UInt.fst(182,8-185,70)
               (and
                (implies
                 ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(182,29-185,70)
                 (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(357,54-357,55)
                 (or
                  label_4
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(182,29-185,70)
                  (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))))
                ;; def=FStar.UInt.fst(182,8-185,70); use=FStar.UInt.fst(182,8-185,70)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 (FStar.BitVector.bv_t @x3))
                    ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(182,37-185,70)
                    (not
                     ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(182,37-185,70)
                     (Valid
                      ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(182,37-185,70)
                      (Prims.precedes U_zero U_zero Prims.pos Prims.pos @x3 @x0)))
                    ;; def=FStar.UInt.fst(182,29-182,30); use=FStar.UInt.fst(182,29-182,30)
                    (Valid
                     ;; def=FStar.UInt.fst(182,29-182,30); use=FStar.UInt.fst(182,29-182,30)
                     (Prims.op_Equals_Equals_Equals U_zero Prims.pos Prims.pos @x3 @x0)))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(182,31-185,70)
                   (and
                    (implies
                     ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(182,31-185,70)
                     (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
                     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(357,42-357,43)
                     (or
                      label_5
                      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(182,31-185,70)
                      (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(182,31-185,70)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 Prims.pos)
                        ;; def=FStar.BitVector.fsti(31,11-31,12); use=FStar.UInt.fst(182,31-185,70)
                        (= @x3 @x6))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(182,31-185,70)
                       (forall ((@x7 Term))
                        (! (implies
                          (and
                           (HasType @x7 (Tm_type U_zero))
                           ;; def=Prims.fst(214,17-214,18); use=FStar.UInt.fst(182,31-185,70)
                           (= (FStar.BitVector.bv_t @x3) @x7)
                           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(182,31-185,70)
                           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(182,29-182,30)
                          (or
                           label_6
                           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(182,31-185,70)
                           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                         :qid @query.7)))
                      :qid @query.6))
                    (implies
                     ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(182,37-185,70)
                     (not
                      ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(182,37-185,70)
                      (Valid
                       ;; def=FStar.UInt.fst(182,37-185,70); use=FStar.UInt.fst(182,37-185,70)
                       (Prims.precedes
                        U_zero
                        U_zero
                        (FStar.BitVector.bv_t @x3)
                        (FStar.BitVector.bv_t @x0)
                        @x4
                        @x1)))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(182,31-185,70)
                     (and
                      (implies
                       ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(182,31-185,70)
                       (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
                       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(357,42-357,43)
                       (or
                        label_7
                        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(182,31-185,70)
                        (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(182,31-185,70)
                      (forall ((@x6 Term))
                       (! (implies
                         (and
                          (HasType @x6 Prims.pos)
                          ;; def=FStar.BitVector.fsti(31,11-31,12); use=FStar.UInt.fst(182,31-185,70)
                          (= @x3 @x6))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(182,31-185,70)
                         (forall ((@x7 Term))
                          (! (implies
                            (and
                             (HasType @x7 (Tm_type U_zero))
                             ;; def=Prims.fst(466,14-466,15); use=FStar.UInt.fst(182,31-185,70)
                             (= (FStar.BitVector.bv_t @x3) @x7)
                             ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(182,31-185,70)
                             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(182,29-182,30)
                            (or
                             label_8
                             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(182,31-185,70)
                             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                           :qid @query.9)))
                        :qid @query.8))
                      (implies
                       ;; def=FStar.UInt.fst(182,31-182,32); use=FStar.UInt.fst(182,31-182,32)
                       (Valid
                        ;; def=FStar.UInt.fst(182,31-182,32); use=FStar.UInt.fst(182,31-182,32)
                        (Prims.op_Equals_Equals_Equals
                         U_zero
                         (FStar.BitVector.bv_t @x3)
                         (FStar.BitVector.bv_t @x0)
                         @x4
                         @x1))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(182,31-185,70)
                       (and
                        (implies
                         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(182,31-185,70)
                         (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(357,54-357,55)
                         (or
                          label_9
                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(182,31-185,70)
                          (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(182,31-185,70)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 Prims.pos)
                            ;; def=FStar.BitVector.fsti(31,11-31,12); use=FStar.UInt.fst(182,31-185,70)
                            (= @x3 @x6))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(182,31-185,70)
                           (forall ((@x7 Term))
                            (! (implies
                              (and
                               (HasType @x7 (Tm_type U_zero))
                               ;; def=Prims.fst(214,17-214,18); use=FStar.UInt.fst(182,31-185,70)
                               (= (FStar.BitVector.bv_t @x3) @x7)
                               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(182,31-185,70)
                               (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(182,29-182,30)
                              (or
                               label_10
                               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(182,31-185,70)
                               (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                             :qid @query.11)))
                          :qid @query.10))))))))
                  :qid @query.5))))
              :qid @query.4))))
          :qid @query.3))
        ;; def=FStar.UInt.fst(182,0-185,70); use=FStar.UInt.fst(182,0-185,70)
        (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
         (! (implies
           (and
            (HasType @x3 Prims.pos)
            (HasType @x4 (FStar.BitVector.bv_t @x3))
            (HasType @x5 (Tm_refine_9fb698ad39329945d17d54c0c33c391b @x3 @x0 @x4 @x1 @x2))
            (HasType @x6 (Prims.squash (FStar.BitVector.is_subset_vec @x3 @x4 @x5))))
           ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(182,8-182,27)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(182,8-182,27)
             (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(357,42-357,43)
             (or
              label_11
              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(182,8-182,27)
              (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(182,8-182,27)
            (forall ((@x7 Term))
             (! (implies
               (and
                (HasType @x7 Prims.pos)
                ;; def=FStar.UInt.fsti(185,19-357,27); use=FStar.UInt.fst(182,8-182,27)
                (= @x3 @x7))
               ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(182,8-182,27)
               (forall ((@x8 Term))
                (! (implies
                  (and
                   (HasType @x8 (FStar.UInt.uint_t @x3))
                   ;; def=FStar.UInt.fsti(185,45-358,61); use=FStar.UInt.fst(182,8-182,27)
                   (= (FStar.UInt.from_vec @x3 @x4) @x8))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fst(182,8-182,27)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType @x9 (FStar.UInt.uint_t @x3))
                      ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fst(182,8-182,27)
                      (= @x9 (FStar.UInt.from_vec @x3 @x4))
                      ;; def=FStar.UInt.fst(182,8-182,27); use=FStar.UInt.fst(182,8-182,27)
                      (= (FStar.UInt.from_vec @x3 @x4) @x9)
                      ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(182,8-182,27)
                      (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0))))
                     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(357,54-357,55)
                     (or
                      label_12
                      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(182,8-182,27)
                      (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))))
                    :qid @query.15)))
                 :qid @query.14)))
              :qid @query.13))))
          :qid @query.12))))
      :qid @query.2))))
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

; QUERY ID: (FStar.UInt.subset_vec_le_lemma, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.logand_le’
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
   ;; def=FStar.UInt.fsti(361,0-363,56); use=FStar.UInt.fsti(361,0-363,56)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Prims.pos)
      ;; def=FStar.UInt.fsti(361,0-363,56); use=FStar.UInt.fsti(361,0-363,56)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(361,34-361,35)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(361,34-361,35)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(361,34-361,35)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=FStar.UInt.fsti(361,0-363,56); use=FStar.UInt.fsti(361,0-363,56)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(361,48-361,49)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(361,48-361,49)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(361,48-361,49)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logand_le, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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
; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt.logand a b <= a /\ FStar.UInt.logand a b <= b ==> p pure_result) ==>
;     (n > 0 ==> n >= 0) /\
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: FStar.BitVector.bv_t n).
;             FStar.UInt.to_vec a == any_result ==>
;             (n > 0 ==> n >= 0) /\
;             (n > 0 ==> n >= 0) /\
;             (forall (any_result: Prims.pos).
;                 n == any_result ==>
;                 (forall (any_result: FStar.BitVector.bv_t n).
;                     FStar.UInt.to_vec b == any_result ==>
;                     (n > 0 ==> n >= 0) /\
;                     (n > 0 ==> n >= 0) /\
;                     (forall (any_result: Prims.pos).
;                         n == any_result ==>
;                         (forall (any_result: FStar.BitVector.bv_t n).
;                             FStar.UInt.to_vec (FStar.UInt.logand a b) == any_result ==>
;                             FStar.BitVector.is_subset_vec any_result any_result /\
;                             (forall (pure_result: Prims.unit).
;                                 FStar.UInt.from_vec any_result <= FStar.UInt.from_vec any_result ==>
;                                 FStar.BitVector.is_subset_vec any_result any_result /\
;                                 (forall (pure_result: Prims.unit).
;                                     FStar.UInt.from_vec any_result <= FStar.UInt.from_vec any_result ==>
;                                     p pure_result))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logand_le’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(187,22-192,32)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.UInt.fsti(363,17-363,34); use=FStar.UInt.fst(187,22-192,32)
              (or
               label_2
               ;; def=FStar.UInt.fsti(363,17-363,34); use=FStar.UInt.fst(187,22-192,32)
               (<= (BoxInt_proj_0 (FStar.UInt.logand @x0 @x1 @x2)) (BoxInt_proj_0 @x1)))
              ;; def=FStar.UInt.fsti(363,38-363,55); use=FStar.UInt.fst(187,22-192,32)
              (or
               label_3
               ;; def=FStar.UInt.fsti(363,38-363,55); use=FStar.UInt.fst(187,22-192,32)
               (<= (BoxInt_proj_0 (FStar.UInt.logand @x0 @x1 @x2)) (BoxInt_proj_0 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(187,22-192,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(187,22-192,32)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(187,22-192,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(187,22-192,32)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(187,22-192,32)
         (and
          (implies
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(187,22-192,32)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(187,15-187,16)
           (or
            label_4
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(187,22-192,32)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          (implies
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(187,22-192,32)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(187,15-187,16)
           (or
            label_5
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(187,22-192,32)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(187,22-192,32)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.pos)
              ;; def=FStar.UInt.fsti(181,17-181,18); use=FStar.UInt.fst(187,22-192,32)
              (= @x0 @x4))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(187,22-192,32)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 (FStar.BitVector.bv_t @x0))
                 ;; def=FStar.UInt.fst(188,6-188,19); use=FStar.UInt.fst(188,6-188,19)
                 (= (FStar.UInt.to_vec @x0 @x1) @x5))
                ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(187,22-192,32)
                (and
                 (implies
                  ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(188,22-192,32)
                  (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(187,15-187,16)
                  (or
                   label_6
                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(188,22-192,32)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 (implies
                  ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(187,22-192,32)
                  (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(187,15-187,16)
                  (or
                   label_7
                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(187,22-192,32)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(187,22-192,32)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.pos)
                     ;; def=FStar.UInt.fsti(181,17-181,18); use=FStar.UInt.fst(187,22-192,32)
                     (= @x0 @x6))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(187,22-192,32)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 (FStar.BitVector.bv_t @x0))
                        ;; def=FStar.UInt.fst(189,6-189,19); use=FStar.UInt.fst(189,6-189,19)
                        (= (FStar.UInt.to_vec @x0 @x2) @x7))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(187,22-192,32)
                       (and
                        (implies
                         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(189,22-192,32)
                         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(187,15-187,16)
                         (or
                          label_8
                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(189,22-192,32)
                          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                        (implies
                         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(187,22-192,32)
                         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(187,15-187,16)
                         (or
                          label_9
                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(187,22-192,32)
                          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(187,22-192,32)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 Prims.pos)
                            ;; def=FStar.UInt.fsti(181,17-181,18); use=FStar.UInt.fst(187,22-192,32)
                            (= @x0 @x8))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(187,22-192,32)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 (FStar.BitVector.bv_t @x0))
                               ;; def=FStar.UInt.fst(190,6-190,32); use=FStar.UInt.fst(190,6-190,32)
                               (= (FStar.UInt.to_vec @x0 (FStar.UInt.logand @x0 @x1 @x2)) @x9))
                              ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(191,2-191,21)
                              (and
                               ;; def=FStar.UInt.fsti(358,18-358,38); use=FStar.UInt.fst(191,2-191,21)
                               (or
                                label_10
                                ;; def=FStar.UInt.fsti(358,18-358,38); use=FStar.UInt.fst(191,2-191,21)
                                (Valid
                                 ;; def=FStar.UInt.fsti(358,18-358,38); use=FStar.UInt.fst(191,2-191,21)
                                 (FStar.BitVector.is_subset_vec @x0 @x9 @x5)))
                               ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(191,2-191,21)
                               (forall ((@x10 Term))
                                (! (implies
                                  (and
                                   (HasType @x10 Prims.unit)
                                   ;; def=FStar.UInt.fsti(358,49-358,77); use=FStar.UInt.fst(191,2-191,21)
                                   (<=
                                    (BoxInt_proj_0 (FStar.UInt.from_vec @x0 @x9))
                                    (BoxInt_proj_0 (FStar.UInt.from_vec @x0 @x5))))
                                  ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(192,2-192,21)
                                  (and
                                   ;; def=FStar.UInt.fsti(358,18-358,38); use=FStar.UInt.fst(192,2-192,21)
                                   (or
                                    label_11
                                    ;; def=FStar.UInt.fsti(358,18-358,38); use=FStar.UInt.fst(192,2-192,21)
                                    (Valid
                                     ;; def=FStar.UInt.fsti(358,18-358,38); use=FStar.UInt.fst(192,2-192,21)
                                     (FStar.BitVector.is_subset_vec @x0 @x9 @x7)))
                                   ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(192,2-192,21)
                                   (forall ((@x11 Term))
                                    (! (implies
                                      (and
                                       (HasType @x11 Prims.unit)
                                       ;; def=FStar.UInt.fsti(358,49-358,77); use=FStar.UInt.fst(192,2-192,21)
                                       (<=
                                        (BoxInt_proj_0 (FStar.UInt.from_vec @x0 @x9))
                                        (BoxInt_proj_0 (FStar.UInt.from_vec @x0 @x7))))
                                      ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(192,2-192,21)
                                      (Valid
                                       ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(192,2-192,21)
                                       (ApplyTT @x3 @x11)))
                                     :qid @query.10))))
                                 :qid @query.9))))
                             :qid @query.8)))
                          :qid @query.7))))
                      :qid @query.6)))
                   :qid @query.5))))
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

; QUERY ID: (FStar.UInt.logand_le, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let logand_le’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(187,22-192,32)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(187,15-187,16)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(187,22-192,32)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(187,22-192,32)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(187,15-187,16)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(187,22-192,32)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logand_le, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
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
 (! ;; def=FStar.UInt.fsti(367,18-367,22); use=FStar.UInt.fsti(367,2-367,7)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.UInt.uint_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos)
;     (a: FStar.UInt.uint_t n)
;     (b: FStar.UInt.uint_t n)
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Type0).
;             FStar.UInt.uint_t n == any_result ==> Prims.hasEq (FStar.UInt.uint_t n))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.logxor_commutative’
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
   ;; def=FStar.UInt.fsti(366,0-367,65); use=FStar.UInt.fsti(366,0-367,65)
   (and
    ;; def=FStar.UInt.fsti(366,0-367,65); use=FStar.UInt.fsti(366,0-367,65)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.UInt.fsti(366,0-367,65); use=FStar.UInt.fsti(366,0-367,65)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(366,43-366,44)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(366,43-366,44)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(366,43-366,44)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.UInt.fsti(366,0-367,65); use=FStar.UInt.fsti(366,0-367,65)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.UInt.uint_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(366,57-366,58)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(366,57-366,58)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(366,57-366,58)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.UInt.fsti(366,0-367,65); use=FStar.UInt.fsti(366,0-367,65)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(367,33-367,64)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(367,42-367,43)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(367,42-367,43)
         (or
          label_3
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(367,42-367,43)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(367,33-367,64)
        (forall ((@x4 Term))
         (! (implies
           (and
            (HasType @x4 Prims.pos)
            ;; def=FStar.UInt.fsti(53,13-366,26); use=FStar.UInt.fsti(367,33-367,64)
            (= @x0 @x4))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(367,33-367,64)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 (Tm_type U_zero))
               ;; def=Prims.fst(556,34-556,40); use=FStar.UInt.fsti(367,34-367,49)
               (= (FStar.UInt.uint_t @x0) @x5))
              ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(367,34-367,40)
              (or
               label_4
               ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(367,34-367,40)
               (Valid
                ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(367,34-367,40)
                (Prims.hasEq U_zero (FStar.UInt.uint_t @x0)))))
             :qid @query.4)))
          :qid @query.3))))
      :qid @query.2))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logxor_commutative, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.UInt.logxor_definition
;;; Fact-ids: Name FStar.UInt.logxor_definition; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0))
      (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.UInt.fsti(319,17-319,60); use=FStar.UInt.fst(166,4-166,21)
     (=
      (FStar.UInt.nth @x0 (FStar.UInt.logxor @x0 @x1 @x2) @x3)
      (Prims.op_disEquality Prims.bool (FStar.UInt.nth @x0 @x1 @x3) (FStar.UInt.nth @x0 @x2 @x3))))
    :pattern ((FStar.UInt.nth @x0 (FStar.UInt.logxor @x0 @x1 @x2) @x3))
    :qid lemma_FStar.UInt.logxor_definition))
  :named lemma_FStar.UInt.logxor_definition))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt.logxor a b = FStar.UInt.logxor b a ==> p pure_result) ==>
;     (forall (i: Prims.nat{i < n}).
;         FStar.UInt.nth (FStar.UInt.logxor a b) i = FStar.UInt.nth (FStar.UInt.logxor b a) i) /\
;     (forall (pure_result: Prims.unit).
;         FStar.UInt.logxor a b = FStar.UInt.logxor b a ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logxor_commutative’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(194,32-194,76)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.UInt.fsti(367,33-367,64); use=FStar.UInt.fst(194,32-194,76)
              (or
               label_2
               ;; def=FStar.UInt.fsti(367,33-367,64); use=FStar.UInt.fst(194,32-194,76)
               (= (FStar.UInt.logxor @x0 @x1 @x2) (FStar.UInt.logxor @x0 @x2 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(194,32-194,76)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(194,32-194,76)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(194,32-194,76)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(194,32-194,76)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(194,32-194,76)
         (and
          ;; def=FStar.UInt.fsti(274,18-274,58); use=FStar.UInt.fst(194,32-194,41)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
             ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fst(194,32-194,41)
             (or
              label_3
              ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fst(194,32-194,41)
              (=
               (FStar.UInt.nth @x0 (FStar.UInt.logxor @x0 @x1 @x2) @x4)
               (FStar.UInt.nth @x0 (FStar.UInt.logxor @x0 @x2 @x1) @x4))))
            :qid @query.3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(194,32-194,76)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.unit)
              ;; def=FStar.UInt.fsti(275,17-275,22); use=FStar.UInt.fst(194,32-194,41)
              (= (FStar.UInt.logxor @x0 @x1 @x2) (FStar.UInt.logxor @x0 @x2 @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(194,32-194,76)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(194,32-194,76)
              (ApplyTT @x3 @x4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logxor_commutative, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let logxor_commutative’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(194,32-194,76)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(194,24-194,25)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(194,32-194,76)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(194,32-194,76)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(194,24-194,25)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(194,32-194,76)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logxor_commutative, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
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
 (! ;; def=FStar.UInt.fsti(370,18-370,22); use=FStar.UInt.fsti(370,2-370,7)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.UInt.uint_t n).
;         (n > 0 ==> n >= 0) /\
;         (forall (b: FStar.UInt.uint_t n).
;             (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;             n > 0 ==> n >= 0))) /\
; (forall (n: Prims.pos)
;     (a: FStar.UInt.uint_t n)
;     (b: FStar.UInt.uint_t n)
;     (c: FStar.UInt.uint_t n)
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Type0).
;             FStar.UInt.uint_t n == any_result ==> Prims.hasEq (FStar.UInt.uint_t n))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.logxor_associative’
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
   ;; def=FStar.UInt.fsti(369,0-370,93); use=FStar.UInt.fsti(369,0-370,93)
   (and
    ;; def=FStar.UInt.fsti(369,0-370,93); use=FStar.UInt.fsti(369,0-370,93)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.UInt.fsti(369,0-370,93); use=FStar.UInt.fsti(369,0-370,93)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(369,43-369,44)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(369,43-369,44)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(369,43-369,44)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.UInt.fsti(369,0-370,93); use=FStar.UInt.fsti(369,0-370,93)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=FStar.UInt.fsti(369,0-370,93); use=FStar.UInt.fsti(369,0-370,93)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(369,57-369,58)
             (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(369,57-369,58)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(369,57-369,58)
              (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=FStar.UInt.fsti(369,0-370,93); use=FStar.UInt.fsti(369,0-370,93)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 (FStar.UInt.uint_t @x0))
                ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(369,71-369,72)
                (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(369,71-369,72)
               (or
                label_3
                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(369,71-369,72)
                (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
              :qid @query.2))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.UInt.fsti(369,0-370,93); use=FStar.UInt.fsti(369,0-370,93)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 (FStar.UInt.uint_t @x0))
        (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(370,33-370,92)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(370,42-370,43)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(370,42-370,43)
         (or
          label_4
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(370,42-370,43)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(370,33-370,92)
        (forall ((@x5 Term))
         (! (implies
           (and
            (HasType @x5 Prims.pos)
            ;; def=FStar.UInt.fsti(53,13-369,26); use=FStar.UInt.fsti(370,33-370,92)
            (= @x0 @x5))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(370,33-370,92)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 (Tm_type U_zero))
               ;; def=Prims.fst(556,34-556,40); use=FStar.UInt.fsti(370,34-370,63)
               (= (FStar.UInt.uint_t @x0) @x6))
              ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(370,34-370,40)
              (or
               label_5
               ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(370,34-370,40)
               (Valid
                ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(370,34-370,40)
                (Prims.hasEq U_zero (FStar.UInt.uint_t @x0)))))
             :qid @query.5)))
          :qid @query.4))))
      :qid @query.3))))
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

; QUERY ID: (FStar.UInt.logxor_associative, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n) (c: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt.logxor (FStar.UInt.logxor a b) c = FStar.UInt.logxor a (FStar.UInt.logxor b c) ==>
;         p pure_result) ==>
;     (forall (i: Prims.nat{i < n}).
;         FStar.UInt.nth (FStar.UInt.logxor (FStar.UInt.logxor a b) c) i =
;         FStar.UInt.nth (FStar.UInt.logxor a (FStar.UInt.logxor b c)) i) /\
;     (forall (pure_result: Prims.unit).
;         FStar.UInt.logxor (FStar.UInt.logxor a b) c = FStar.UInt.logxor a (FStar.UInt.logxor b c) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logxor_associative’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0))
       (HasType @x3 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(196,34-196,106)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.UInt.fsti(370,33-370,92); use=FStar.UInt.fst(196,34-196,106)
              (or
               label_2
               ;; def=FStar.UInt.fsti(370,33-370,92); use=FStar.UInt.fst(196,34-196,106)
               (=
                (FStar.UInt.logxor @x0 (FStar.UInt.logxor @x0 @x1 @x2) @x3)
                (FStar.UInt.logxor @x0 @x1 (FStar.UInt.logxor @x0 @x2 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(196,34-196,106)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(196,34-196,106)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(196,34-196,106)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(196,34-196,106)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(196,34-196,106)
         (and
          ;; def=FStar.UInt.fsti(274,18-274,58); use=FStar.UInt.fst(196,34-196,43)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
             ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fst(196,34-196,43)
             (or
              label_3
              ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fst(196,34-196,43)
              (=
               (FStar.UInt.nth @x0 (FStar.UInt.logxor @x0 (FStar.UInt.logxor @x0 @x1 @x2) @x3) @x5)
               (FStar.UInt.nth @x0 (FStar.UInt.logxor @x0 @x1 (FStar.UInt.logxor @x0 @x2 @x3)) @x5))))
            :qid @query.3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(196,34-196,106)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.unit)
              ;; def=FStar.UInt.fsti(275,17-275,22); use=FStar.UInt.fst(196,34-196,43)
              (=
               (FStar.UInt.logxor @x0 (FStar.UInt.logxor @x0 @x1 @x2) @x3)
               (FStar.UInt.logxor @x0 @x1 (FStar.UInt.logxor @x0 @x2 @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(196,34-196,106)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(196,34-196,106)
              (ApplyTT @x4 @x5)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logxor_associative, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (n > 0 ==> n >= 0) /\
;       (forall (b: FStar.UInt.uint_t n).
;           (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;           n > 0 ==> n >= 0))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let logxor_associative’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(196,34-196,106)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(196,24-196,25)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(196,34-196,106)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.UInt.uint_t @x0))
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(196,34-196,106)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(196,24-196,25)
            (or
             label_2
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(196,34-196,106)
             (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (FStar.UInt.uint_t @x0))
               ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(196,34-196,106)
               (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(196,24-196,25)
              (or
               label_3
               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(196,34-196,106)
               (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
             :qid @query.2))))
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

; QUERY ID: (FStar.UInt.logxor_associative, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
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
 (! ;; def=FStar.UInt.fsti(373,18-373,22); use=FStar.UInt.fsti(373,2-373,7)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0) /\
; (forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Type0).
;             FStar.UInt.uint_t n == any_result ==>
;             Prims.hasEq (FStar.UInt.uint_t n) /\
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.UInt.uint_t n ==>
;                 FStar.UInt.uint_t n == return_val ==> n > 0 ==> n >= 0))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.logxor_self’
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
   ;; def=FStar.UInt.fsti(372,0-373,58); use=FStar.UInt.fsti(372,0-373,58)
   (and
    ;; def=FStar.UInt.fsti(372,0-373,58); use=FStar.UInt.fsti(372,0-373,58)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(372,36-372,37)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(372,36-372,37)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(372,36-372,37)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.UInt.fsti(372,0-373,58); use=FStar.UInt.fsti(372,0-373,58)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(373,33-373,57)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(373,42-373,43)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(373,42-373,43)
         (or
          label_2
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(373,42-373,43)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(373,33-373,57)
        (forall ((@x3 Term))
         (! (implies
           (and
            (HasType @x3 Prims.pos)
            ;; def=FStar.UInt.fsti(53,13-372,19); use=FStar.UInt.fsti(373,33-373,57)
            (= @x0 @x3))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(373,33-373,57)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Tm_type U_zero))
               ;; def=Prims.fst(556,34-556,40); use=FStar.UInt.fsti(373,34-373,49)
               (= (FStar.UInt.uint_t @x0) @x4))
              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(373,33-373,57)
              (and
               ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(373,34-373,40)
               (or
                label_3
                ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(373,34-373,40)
                (Valid
                 ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(373,34-373,40)
                 (Prims.hasEq U_zero (FStar.UInt.uint_t @x0))))
               ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(373,33-373,57)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Prims.eqtype)
                   ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(373,33-373,57)
                   (= @x5 (FStar.UInt.uint_t @x0))
                   ;; def=Prims.fst(556,31-556,32); use=FStar.UInt.fsti(373,33-373,57)
                   (= (FStar.UInt.uint_t @x0) @x5)
                   ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(373,55-373,56)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(373,55-373,56)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(373,55-373,56)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.4))))
             :qid @query.3)))
          :qid @query.2))))
      :qid @query.1))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logxor_self, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.UInt.logxor a a = FStar.UInt.zero n ==> p pure_result) ==>
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: FStar.UInt.uint_t n).
;             FStar.UInt.zero n == any_result ==>
;             (forall (i: Prims.nat{i < n}).
;                 FStar.UInt.nth (FStar.UInt.logxor a a) i = FStar.UInt.nth (FStar.UInt.zero n) i) /\
;             (forall (pure_result: Prims.unit).
;                 FStar.UInt.logxor a a = FStar.UInt.zero n ==> p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logxor_self’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(198,23-198,60)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.UInt.fsti(373,33-373,57); use=FStar.UInt.fst(198,23-198,60)
              (or
               label_2
               ;; def=FStar.UInt.fsti(373,33-373,57); use=FStar.UInt.fst(198,23-198,60)
               (= (FStar.UInt.logxor @x0 @x1 @x1) (FStar.UInt.zero @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(198,23-198,60)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(198,23-198,60)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(198,23-198,60)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(198,23-198,60)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(198,23-198,60)
         (and
          (implies
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(198,58-198,59)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(198,58-198,59)
           (or
            label_3
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(198,58-198,59)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(198,23-198,60)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.pos)
              ;; def=FStar.UInt.fsti(57,10-57,11); use=FStar.UInt.fst(198,23-198,60)
              (= @x0 @x3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(198,23-198,60)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.UInt.uint_t @x0))
                 ;; def=FStar.UInt.fsti(273,39-273,40); use=FStar.UInt.fst(198,23-198,60)
                 (= (FStar.UInt.zero @x0) @x4))
                ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(198,23-198,32)
                (and
                 ;; def=FStar.UInt.fsti(274,18-274,58); use=FStar.UInt.fst(198,23-198,32)
                 (forall ((@x5 Term))
                  (! (implies
                    (HasType @x5 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
                    ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fst(198,23-198,32)
                    (or
                     label_4
                     ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fst(198,23-198,32)
                     (=
                      (FStar.UInt.nth @x0 (FStar.UInt.logxor @x0 @x1 @x1) @x5)
                      (FStar.UInt.nth @x0 (FStar.UInt.zero @x0) @x5))))
                   :qid @query.5))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(198,23-198,32)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 Prims.unit)
                     ;; def=FStar.UInt.fsti(275,17-275,22); use=FStar.UInt.fst(198,23-198,32)
                     (= (FStar.UInt.logxor @x0 @x1 @x1) (FStar.UInt.zero @x0)))
                    ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(198,23-198,32)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(198,23-198,32)
                     (ApplyTT @x2 @x5)))
                   :qid @query.6))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logxor_self, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let logxor_self’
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
       (HasType @x0 Prims.pos)
       ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(198,23-198,60)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(198,17-198,18)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(198,23-198,60)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt.logxor_self, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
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
 (! ;; def=FStar.UInt.fsti(376,18-376,22); use=FStar.UInt.fsti(376,2-376,7)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0) /\
; (forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Type0).
;             FStar.UInt.uint_t n == any_result ==>
;             Prims.hasEq (FStar.UInt.uint_t n) /\
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.UInt.uint_t n ==>
;                 FStar.UInt.uint_t n == return_val ==> n > 0 ==> n >= 0))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.logxor_lemma_1’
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
   ;; def=FStar.UInt.fsti(375,0-376,60); use=FStar.UInt.fsti(375,0-376,60)
   (and
    ;; def=FStar.UInt.fsti(375,0-376,60); use=FStar.UInt.fsti(375,0-376,60)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(375,39-375,40)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(375,39-375,40)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(375,39-375,40)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.UInt.fsti(375,0-376,60); use=FStar.UInt.fsti(375,0-376,60)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(376,33-376,59)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(376,42-376,43)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(376,42-376,43)
         (or
          label_2
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(376,42-376,43)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(376,33-376,59)
        (forall ((@x3 Term))
         (! (implies
           (and
            (HasType @x3 Prims.pos)
            ;; def=FStar.UInt.fsti(53,13-375,22); use=FStar.UInt.fsti(376,33-376,59)
            (= @x0 @x3))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(376,33-376,59)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Tm_type U_zero))
               ;; def=Prims.fst(556,34-556,40); use=FStar.UInt.fsti(376,34-376,56)
               (= (FStar.UInt.uint_t @x0) @x4))
              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(376,33-376,59)
              (and
               ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(376,34-376,40)
               (or
                label_3
                ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(376,34-376,40)
                (Valid
                 ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(376,34-376,40)
                 (Prims.hasEq U_zero (FStar.UInt.uint_t @x0))))
               ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(376,33-376,59)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Prims.eqtype)
                   ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(376,33-376,59)
                   (= @x5 (FStar.UInt.uint_t @x0))
                   ;; def=Prims.fst(556,31-556,32); use=FStar.UInt.fsti(376,33-376,59)
                   (= (FStar.UInt.uint_t @x0) @x5)
                   ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(376,52-376,53)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(376,52-376,53)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(376,52-376,53)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.4))))
             :qid @query.3)))
          :qid @query.2))))
      :qid @query.1))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logxor_lemma_1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.UInt.logxor a (FStar.UInt.zero n) = a ==> p pure_result
;     ) ==>
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: FStar.UInt.uint_t n).
;             FStar.UInt.zero n == any_result ==>
;             (forall (any_result: FStar.UInt.uint_t n).
;                 FStar.UInt.logxor a (FStar.UInt.zero n) == any_result ==>
;                 (forall (i: Prims.nat{i < n}).
;                     FStar.UInt.nth (FStar.UInt.logxor a (FStar.UInt.zero n)) i = FStar.UInt.nth a i) /\
;                 (forall (pure_result: Prims.unit).
;                     FStar.UInt.logxor a (FStar.UInt.zero n) = a ==> p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logxor_lemma_1’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(200,26-200,63)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.UInt.fsti(376,33-376,59); use=FStar.UInt.fst(200,26-200,63)
              (or
               label_2
               ;; def=FStar.UInt.fsti(376,33-376,59); use=FStar.UInt.fst(200,26-200,63)
               (= (FStar.UInt.logxor @x0 @x1 (FStar.UInt.zero @x0)) @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(200,26-200,63)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(200,26-200,63)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(200,26-200,63)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(200,26-200,63)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(200,26-200,63)
         (and
          (implies
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(200,58-200,59)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(200,58-200,59)
           (or
            label_3
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(200,58-200,59)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(200,26-200,63)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.pos)
              ;; def=FStar.UInt.fsti(57,10-57,11); use=FStar.UInt.fst(200,26-200,63)
              (= @x0 @x3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(200,26-200,63)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.UInt.uint_t @x0))
                 ;; def=FStar.UInt.fsti(302,34-302,35); use=FStar.UInt.fst(200,26-200,63)
                 (= (FStar.UInt.zero @x0) @x4))
                ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(200,26-200,63)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 (FStar.UInt.uint_t @x0))
                    ;; def=FStar.UInt.fsti(273,25-273,26); use=FStar.UInt.fst(200,26-200,63)
                    (= (FStar.UInt.logxor @x0 @x1 (FStar.UInt.zero @x0)) @x5))
                   ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(200,26-200,35)
                   (and
                    ;; def=FStar.UInt.fsti(274,18-274,58); use=FStar.UInt.fst(200,26-200,35)
                    (forall ((@x6 Term))
                     (! (implies
                       (HasType @x6 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
                       ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fst(200,26-200,35)
                       (or
                        label_4
                        ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fst(200,26-200,35)
                        (=
                         (FStar.UInt.nth @x0 (FStar.UInt.logxor @x0 @x1 (FStar.UInt.zero @x0)) @x6)
                         (FStar.UInt.nth @x0 @x1 @x6))))
                      :qid @query.6))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(200,26-200,35)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 Prims.unit)
                        ;; def=FStar.UInt.fsti(275,17-275,22); use=FStar.UInt.fst(200,26-200,35)
                        (= (FStar.UInt.logxor @x0 @x1 (FStar.UInt.zero @x0)) @x1))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(200,26-200,35)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(200,26-200,35)
                        (ApplyTT @x2 @x6)))
                      :qid @query.7))))
                  :qid @query.5)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logxor_lemma_1, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let logxor_lemma_1’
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
       (HasType @x0 Prims.pos)
       ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(200,26-200,63)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(200,20-200,21)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(200,26-200,63)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt.logxor_lemma_1, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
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
 (! ;; def=FStar.UInt.fsti(379,18-379,22); use=FStar.UInt.fsti(379,2-379,7)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0) /\
; (forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Type0).
;             FStar.UInt.uint_t n == any_result ==>
;             Prims.hasEq (FStar.UInt.uint_t n) /\
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.UInt.uint_t n ==>
;                 FStar.UInt.uint_t n == return_val ==> n > 0 ==> n >= 0))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.logxor_lemma_2’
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
   ;; def=FStar.UInt.fsti(378,0-379,70); use=FStar.UInt.fsti(378,0-379,70)
   (and
    ;; def=FStar.UInt.fsti(378,0-379,70); use=FStar.UInt.fsti(378,0-379,70)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(378,39-378,40)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(378,39-378,40)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(378,39-378,40)
        (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=FStar.UInt.fsti(378,0-379,70); use=FStar.UInt.fsti(378,0-379,70)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(379,33-379,69)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(379,42-379,43)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(379,42-379,43)
         (or
          label_2
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(379,42-379,43)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(379,33-379,69)
        (forall ((@x3 Term))
         (! (implies
           (and
            (HasType @x3 Prims.pos)
            ;; def=FStar.UInt.fsti(53,13-378,22); use=FStar.UInt.fsti(379,33-379,69)
            (= @x0 @x3))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(379,33-379,69)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Tm_type U_zero))
               ;; def=Prims.fst(556,34-556,40); use=FStar.UInt.fsti(379,34-379,56)
               (= (FStar.UInt.uint_t @x0) @x4))
              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(379,33-379,69)
              (and
               ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(379,34-379,40)
               (or
                label_3
                ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(379,34-379,40)
                (Valid
                 ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(379,34-379,40)
                 (Prims.hasEq U_zero (FStar.UInt.uint_t @x0))))
               ;; def=Prims.fst(322,2-322,58); use=FStar.UInt.fsti(379,33-379,69)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Prims.eqtype)
                   ;; def=Prims.fst(322,26-322,41); use=FStar.UInt.fsti(379,33-379,69)
                   (= @x5 (FStar.UInt.uint_t @x0))
                   ;; def=Prims.fst(556,31-556,32); use=FStar.UInt.fsti(379,33-379,69)
                   (= (FStar.UInt.uint_t @x0) @x5)
                   ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(379,52-379,53)
                   (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(379,52-379,53)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(379,52-379,53)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.4))))
             :qid @query.3)))
          :qid @query.2))))
      :qid @query.1))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logxor_lemma_2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.UInt.lognot_definition
;;; Fact-ids: Name FStar.UInt.lognot_definition; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.UInt.fsti(329,17-329,50); use=FStar.UInt.fst(170,4-170,21)
     (=
      (FStar.UInt.nth @x0 (FStar.UInt.lognot @x0 @x1) @x2)
      (Prims.op_Negation (FStar.UInt.nth @x0 @x1 @x2))))
    :pattern ((FStar.UInt.nth @x0 (FStar.UInt.lognot @x0 @x1) @x2))
    :qid lemma_FStar.UInt.lognot_definition))
  :named lemma_FStar.UInt.lognot_definition))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.UInt.logxor a (FStar.UInt.ones n) = FStar.UInt.lognot a ==> p pure_result) ==>
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: FStar.UInt.uint_t n).
;             FStar.UInt.ones n == any_result ==>
;             (forall (any_result: FStar.UInt.uint_t n).
;                 FStar.UInt.logxor a (FStar.UInt.ones n) == any_result ==>
;                 (forall (i: Prims.nat{i < n}).
;                     FStar.UInt.nth (FStar.UInt.logxor a (FStar.UInt.ones n)) i =
;                     FStar.UInt.nth (FStar.UInt.lognot a) i) /\
;                 (forall (pure_result: Prims.unit).
;                     FStar.UInt.logxor a (FStar.UInt.ones n) = FStar.UInt.lognot a ==> p pure_result)
;             )))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logxor_lemma_2’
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
      (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(202,26-202,75)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.UInt.fsti(379,33-379,69); use=FStar.UInt.fst(202,26-202,75)
              (or
               label_2
               ;; def=FStar.UInt.fsti(379,33-379,69); use=FStar.UInt.fst(202,26-202,75)
               (= (FStar.UInt.logxor @x0 @x1 (FStar.UInt.ones @x0)) (FStar.UInt.lognot @x0 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(202,26-202,75)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(202,26-202,75)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(202,26-202,75)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(202,26-202,75)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(202,26-202,75)
         (and
          (implies
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(202,58-202,59)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(202,58-202,59)
           (or
            label_3
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(202,58-202,59)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(202,26-202,75)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.pos)
              ;; def=FStar.UInt.fsti(64,10-64,11); use=FStar.UInt.fst(202,26-202,75)
              (= @x0 @x3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(202,26-202,75)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.UInt.uint_t @x0))
                 ;; def=FStar.UInt.fsti(302,34-302,35); use=FStar.UInt.fst(202,26-202,75)
                 (= (FStar.UInt.ones @x0) @x4))
                ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(202,26-202,75)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 (FStar.UInt.uint_t @x0))
                    ;; def=FStar.UInt.fsti(273,25-273,26); use=FStar.UInt.fst(202,26-202,75)
                    (= (FStar.UInt.logxor @x0 @x1 (FStar.UInt.ones @x0)) @x5))
                   ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(202,26-202,35)
                   (and
                    ;; def=FStar.UInt.fsti(274,18-274,58); use=FStar.UInt.fst(202,26-202,35)
                    (forall ((@x6 Term))
                     (! (implies
                       (HasType @x6 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
                       ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fst(202,26-202,35)
                       (or
                        label_4
                        ;; def=FStar.UInt.fsti(274,41-274,58); use=FStar.UInt.fst(202,26-202,35)
                        (=
                         (FStar.UInt.nth @x0 (FStar.UInt.logxor @x0 @x1 (FStar.UInt.ones @x0)) @x6)
                         (FStar.UInt.nth @x0 (FStar.UInt.lognot @x0 @x1) @x6))))
                      :qid @query.6))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(202,26-202,35)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 Prims.unit)
                        ;; def=FStar.UInt.fsti(275,17-275,22); use=FStar.UInt.fst(202,26-202,35)
                        (=
                         (FStar.UInt.logxor @x0 @x1 (FStar.UInt.ones @x0))
                         (FStar.UInt.lognot @x0 @x1)))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(202,26-202,35)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(202,26-202,35)
                        (ApplyTT @x2 @x6)))
                      :qid @query.7))))
                  :qid @query.5)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logxor_lemma_2, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let logxor_lemma_2’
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
       (HasType @x0 Prims.pos)
       ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(202,26-202,75)
       (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(202,20-202,21)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(202,26-202,75)
       (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.UInt.logxor_lemma_2, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.xor (Term Term) Term)
; Equation for FStar.UInt.xor
;;; Fact-ids: Name FStar.UInt.xor; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(381,12-381,15); use=FStar.UInt.fsti(381,12-381,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt.xor @x0 @x1) (Prims.op_disEquality Prims.bool @x0 @x1))
    :pattern ((FStar.UInt.xor @x0 @x1))
    :qid equation_FStar.UInt.xor))
  :named equation_FStar.UInt.xor))
; free var typing
;;; Fact-ids: Name FStar.UInt.xor; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(381,12-381,15); use=FStar.UInt.fsti(381,12-381,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.bool) (HasType @x1 Prims.bool))
     (HasType (FStar.UInt.xor @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt.xor @x0 @x1))
    :qid typing_FStar.UInt.xor))
  :named typing_FStar.UInt.xor))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Prims.bool) (_: Prims.bool).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.UInt.xor (FStar.UInt.xor _ _) _ = _ ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let xor_lemma’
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
      (and (HasType @x0 Prims.bool) (HasType @x1 Prims.bool))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(204,20-204,22)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.UInt.fsti(385,12-385,33); use=FStar.UInt.fst(204,20-204,22)
              (or
               label_2
               ;; def=FStar.UInt.fsti(385,12-385,33); use=FStar.UInt.fst(204,20-204,22)
               (= (FStar.UInt.xor (FStar.UInt.xor @x0 @x1) @x1) @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(204,20-204,22)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(204,20-204,22)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(204,20-204,22)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(204,20-204,22)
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

; QUERY ID: (FStar.UInt.xor_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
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
 (! ;; def=FStar.UInt.fsti(388,54-389,35); use=FStar.UInt.fsti(388,54-388,59)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.UInt.uint_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos)
;     (a: FStar.UInt.uint_t n)
;     (b: FStar.UInt.uint_t n)
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Type0).
;             FStar.UInt.uint_t n == any_result ==> Prims.hasEq (FStar.UInt.uint_t n))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.logxor_inv’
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
   ;; def=FStar.UInt.fsti(388,0-389,35); use=FStar.UInt.fsti(388,0-389,35)
   (and
    ;; def=FStar.UInt.fsti(388,0-389,35); use=FStar.UInt.fsti(388,0-389,35)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.UInt.fsti(388,0-389,35); use=FStar.UInt.fsti(388,0-389,35)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(388,35-388,36)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(388,35-388,36)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(388,35-388,36)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.UInt.fsti(388,0-389,35); use=FStar.UInt.fsti(388,0-389,35)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.UInt.uint_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(388,49-388,50)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(388,49-388,50)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(388,49-388,50)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.UInt.fsti(388,0-389,35); use=FStar.UInt.fsti(388,0-389,35)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(389,2-389,35)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(389,2-389,35)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(388,35-388,36)
         (or
          label_3
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(389,2-389,35)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(389,2-389,35)
        (forall ((@x4 Term))
         (! (implies
           (and
            (HasType @x4 Prims.pos)
            ;; def=FStar.UInt.fsti(53,13-388,18); use=FStar.UInt.fsti(389,2-389,35)
            (= @x0 @x4))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(389,2-389,35)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 (Tm_type U_zero))
               ;; def=Prims.fst(556,34-556,40); use=FStar.UInt.fsti(389,3-389,6)
               (= (FStar.UInt.uint_t @x0) @x5))
              ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(389,3-389,4)
              (or
               label_4
               ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(389,3-389,4)
               (Valid
                ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(389,3-389,4)
                (Prims.hasEq U_zero (FStar.UInt.uint_t @x0)))))
             :qid @query.4)))
          :qid @query.3))))
      :qid @query.2))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logxor_inv, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.UInt.xor_lemma
;;; Fact-ids: Name FStar.UInt.xor_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.bool) (HasType @x1 Prims.bool))
     ;; def=FStar.UInt.fsti(385,12-385,33); use=FStar.UInt.fst(204,4-204,13)
     (= (FStar.UInt.xor (FStar.UInt.xor @x0 @x1) @x1) @x0))
    :pattern ((FStar.UInt.xor (FStar.UInt.xor @x0 @x1) @x1))
    :qid lemma_FStar.UInt.xor_lemma))
  :named lemma_FStar.UInt.xor_lemma))
(push) ;; push{1
(declare-fun label_22 () Bool)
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



(declare-fun Tm_refine_cad557f19270a3fdff66371b67b806eb (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(178,26-178,48); use=FStar.UInt.fst(217,6-217,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_cad557f19270a3fdff66371b67b806eb @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cad557f19270a3fdff66371b67b806eb @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cad557f19270a3fdff66371b67b806eb))
  :named refinement_kinding_Tm_refine_cad557f19270a3fdff66371b67b806eb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(178,26-178,48); use=FStar.UInt.fst(217,6-217,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cad557f19270a3fdff66371b67b806eb @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(178,33-178,46); use=FStar.UInt.fst(217,6-217,20)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         Prims.bool
         (FStar.BitVector.logxor_vec @x2 (FStar.BitVector.logxor_vec @x2 @x3 @x4) @x4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cad557f19270a3fdff66371b67b806eb @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_cad557f19270a3fdff66371b67b806eb))
  :named refinement_interpretation_Tm_refine_cad557f19270a3fdff66371b67b806eb))
; haseq for Tm_refine_cad557f19270a3fdff66371b67b806eb
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(178,26-178,48); use=FStar.UInt.fst(217,6-217,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cad557f19270a3fdff66371b67b806eb @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cad557f19270a3fdff66371b67b806eb @x0 @x1 @x2))))
    :qid haseqTm_refine_cad557f19270a3fdff66371b67b806eb))
  :named haseqTm_refine_cad557f19270a3fdff66371b67b806eb))

(declare-fun Tm_abs_4daea45e6c3d03767e501d8e24f0632d (Term Term Term) Term)
; typing_Tm_abs_4daea45e6c3d03767e501d8e24f0632d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(216,6-216,89); use=FStar.UInt.fst(216,6-216,89)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_4daea45e6c3d03767e501d8e24f0632d @x0 @x1 @x2)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_4daea45e6c3d03767e501d8e24f0632d @x0 @x1 @x2))
    :qid typing_Tm_abs_4daea45e6c3d03767e501d8e24f0632d))
  :named typing_Tm_abs_4daea45e6c3d03767e501d8e24f0632d))
; interpretation_Tm_abs_4daea45e6c3d03767e501d8e24f0632d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(216,6-216,89); use=FStar.UInt.fst(216,6-216,89)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_4daea45e6c3d03767e501d8e24f0632d @x1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_LessThan @x0 @x1))
      (Prims.b2t
       (Prims.op_Equality
        Prims.bool
        (FStar.Seq.Base.index
         U_zero
         Prims.bool
         (FStar.BitVector.logxor_vec @x1 (FStar.BitVector.logxor_vec @x1 @x2 @x3) @x3)
         @x0)
        (FStar.Seq.Base.index U_zero Prims.bool @x2 @x0)))))
    :pattern ((ApplyTT (Tm_abs_4daea45e6c3d03767e501d8e24f0632d @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_4daea45e6c3d03767e501d8e24f0632d))
  :named interpretation_Tm_abs_4daea45e6c3d03767e501d8e24f0632d))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(216,6-216,89); use=FStar.UInt.fst(216,6-216,89)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero Prims.nat (Tm_abs_4daea45e6c3d03767e501d8e24f0632d @x0 @x1 @x2)))
     ;; def=FStar.UInt.fst(216,6-216,89); use=FStar.UInt.fst(216,6-216,89)
     (forall ((@x3 Term))
      (! (implies
        (and
         (HasType @x3 Prims.nat)
         ;; def=FStar.UInt.fst(216,23-216,28); use=FStar.UInt.fst(216,23-216,28)
         (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x0)))
        ;; def=FStar.UInt.fst(216,33-216,88); use=FStar.UInt.fst(216,33-216,88)
        (=
         (FStar.Seq.Base.index
          U_zero
          Prims.bool
          (FStar.BitVector.logxor_vec @x0 (FStar.BitVector.logxor_vec @x0 @x1 @x2) @x2)
          @x3)
         (FStar.Seq.Base.index U_zero Prims.bool @x1 @x3)))
       :qid l_quant_interp_f63a661c410413670c9340382e091e5e.1)))
    :pattern
     ((Valid (Prims.l_Forall U_zero Prims.nat (Tm_abs_4daea45e6c3d03767e501d8e24f0632d @x0 @x1 @x2))))
    :qid l_quant_interp_f63a661c410413670c9340382e091e5e))
  :named l_quant_interp_f63a661c410413670c9340382e091e5e))



(declare-fun Tm_abs_f017a75888d65a09cfaef94aea724401 (Term Term Term) Term)
; typing_Tm_abs_f017a75888d65a09cfaef94aea724401
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(212,6-215,77); use=FStar.UInt.fst(212,6-215,77)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_f017a75888d65a09cfaef94aea724401 @x0 @x1 @x2)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_f017a75888d65a09cfaef94aea724401 @x0 @x1 @x2))
    :qid typing_Tm_abs_f017a75888d65a09cfaef94aea724401))
  :named typing_Tm_abs_f017a75888d65a09cfaef94aea724401))
; interpretation_Tm_abs_f017a75888d65a09cfaef94aea724401
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(212,6-215,77); use=FStar.UInt.fst(212,6-215,77)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_f017a75888d65a09cfaef94aea724401 @x1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_LessThan @x0 @x1))
      (Prims.b2t
       (Prims.op_Equality
        Prims.bool
        (FStar.Seq.Base.index
         U_zero
         Prims.bool
         (FStar.BitVector.logxor_vec @x1 (FStar.BitVector.logxor_vec @x1 @x2 @x3) @x3)
         @x0)
        (FStar.UInt.xor
         (FStar.UInt.xor
          (FStar.Seq.Base.index U_zero Prims.bool @x2 @x0)
          (FStar.Seq.Base.index U_zero Prims.bool @x3 @x0))
         (FStar.Seq.Base.index U_zero Prims.bool @x3 @x0))))))
    :pattern ((ApplyTT (Tm_abs_f017a75888d65a09cfaef94aea724401 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_f017a75888d65a09cfaef94aea724401))
  :named interpretation_Tm_abs_f017a75888d65a09cfaef94aea724401))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(212,6-215,77); use=FStar.UInt.fst(212,6-215,77)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero Prims.nat (Tm_abs_f017a75888d65a09cfaef94aea724401 @x0 @x1 @x2)))
     ;; def=FStar.UInt.fst(212,6-215,77); use=FStar.UInt.fst(212,6-215,77)
     (forall ((@x3 Term))
      (! (implies
        (and
         (HasType @x3 Prims.nat)
         ;; def=FStar.UInt.fst(213,4-213,9); use=FStar.UInt.fst(213,4-213,9)
         (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x0)))
        ;; def=FStar.UInt.fst(213,14-215,76); use=FStar.UInt.fst(213,14-215,76)
        (=
         (FStar.Seq.Base.index
          U_zero
          Prims.bool
          (FStar.BitVector.logxor_vec @x0 (FStar.BitVector.logxor_vec @x0 @x1 @x2) @x2)
          @x3)
         (FStar.UInt.xor
          (FStar.UInt.xor
           (FStar.Seq.Base.index U_zero Prims.bool @x1 @x3)
           (FStar.Seq.Base.index U_zero Prims.bool @x2 @x3))
          (FStar.Seq.Base.index U_zero Prims.bool @x2 @x3))))
       :pattern
        ((FStar.Seq.Base.index
          U_zero
          Prims.bool
          (FStar.BitVector.logxor_vec.fuel_instrumented
           ZFuel
           @x0
           (FStar.BitVector.logxor_vec.fuel_instrumented ZFuel @x0 @x1 @x2)
           @x2)
          @x3))
       :qid l_quant_interp_0cce992050e45c76d9410425e1318f77.1)))
    :pattern
     ((Valid (Prims.l_Forall U_zero Prims.nat (Tm_abs_f017a75888d65a09cfaef94aea724401 @x0 @x1 @x2))))
    :qid l_quant_interp_0cce992050e45c76d9410425e1318f77))
  :named l_quant_interp_0cce992050e45c76d9410425e1318f77))



(declare-fun Tm_abs_b6df7946435f50db6a071882b7341e3e (Term Term Term) Term)
; typing_Tm_abs_b6df7946435f50db6a071882b7341e3e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(211,5-211,91); use=FStar.UInt.fst(211,5-211,91)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_b6df7946435f50db6a071882b7341e3e @x0 @x1 @x2)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_b6df7946435f50db6a071882b7341e3e @x0 @x1 @x2))
    :qid typing_Tm_abs_b6df7946435f50db6a071882b7341e3e))
  :named typing_Tm_abs_b6df7946435f50db6a071882b7341e3e))
; interpretation_Tm_abs_b6df7946435f50db6a071882b7341e3e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(211,5-211,91); use=FStar.UInt.fst(211,5-211,91)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_b6df7946435f50db6a071882b7341e3e @x1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_LessThan @x0 @x1))
      (Prims.b2t
       (Prims.op_Equality
        Prims.bool
        (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.logxor_vec @x1 @x2 @x3) @x0)
        (Prims.op_disEquality
         Prims.bool
         (FStar.Seq.Base.index U_zero Prims.bool @x2 @x0)
         (FStar.Seq.Base.index U_zero Prims.bool @x3 @x0))))))
    :pattern ((ApplyTT (Tm_abs_b6df7946435f50db6a071882b7341e3e @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_b6df7946435f50db6a071882b7341e3e))
  :named interpretation_Tm_abs_b6df7946435f50db6a071882b7341e3e))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fst(211,5-211,91); use=FStar.UInt.fst(211,5-211,91)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero Prims.nat (Tm_abs_b6df7946435f50db6a071882b7341e3e @x0 @x1 @x2)))
     ;; def=FStar.UInt.fst(211,5-211,91); use=FStar.UInt.fst(211,5-211,91)
     (forall ((@x3 Term))
      (! (implies
        (and
         (HasType @x3 Prims.nat)
         ;; def=FStar.UInt.fst(211,22-211,27); use=FStar.UInt.fst(211,22-211,27)
         (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x0)))
        ;; def=FStar.UInt.fst(211,32-211,90); use=FStar.UInt.fst(211,32-211,90)
        (=
         (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.logxor_vec @x0 @x1 @x2) @x3)
         (Prims.op_disEquality
          Prims.bool
          (FStar.Seq.Base.index U_zero Prims.bool @x1 @x3)
          (FStar.Seq.Base.index U_zero Prims.bool @x2 @x3))))
       :qid l_quant_interp_4b23e696d4d07feb876c64b755efc9da.1)))
    :pattern
     ((Valid (Prims.l_Forall U_zero Prims.nat (Tm_abs_b6df7946435f50db6a071882b7341e3e @x0 @x1 @x2))))
    :qid l_quant_interp_4b23e696d4d07feb876c64b755efc9da))
  :named l_quant_interp_4b23e696d4d07feb876c64b755efc9da))


; Encoding query formula : forall (n: Prims.pos) (a: FStar.UInt.uint_t n) (b: FStar.UInt.uint_t n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         a = FStar.UInt.logxor (FStar.UInt.logxor a b) b ==> p pure_result) ==>
;     (n > 0 ==> n >= 0) /\
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: FStar.BitVector.bv_t n).
;             FStar.UInt.to_vec a == any_result ==>
;             (n > 0 ==> n >= 0) /\
;             (n > 0 ==> n >= 0) /\
;             (forall (any_result: Prims.pos).
;                 n == any_result ==>
;                 (forall (any_result: FStar.BitVector.bv_t n).
;                     FStar.UInt.to_vec b == any_result ==>
;                     (forall (i: Prims.nat).
;                         i < n ==>
;                         i < FStar.Seq.Base.length (FStar.BitVector.logxor_vec any_result any_result) /\
;                         (forall (any_result: Prims.nat).
;                             i == any_result ==>
;                             (forall (any_result: Prims.bool).
;                                 FStar.Seq.Base.index (FStar.BitVector.logxor_vec any_result
;                                       any_result)
;                                   i ==
;                                 any_result ==>
;                                 i < FStar.Seq.Base.length any_result /\
;                                 (forall (any_result: Prims.nat).
;                                     i == any_result ==>
;                                     (forall (any_result: Prims.bool).
;                                         FStar.Seq.Base.index any_result i == any_result ==>
;                                         i < FStar.Seq.Base.length any_result))))) /\
;                     (forall (any_result: (_: Prims.nat -> Prims.GTot Prims.prop)).
;                         (fun i ->
;                             i < n ==>
;                             FStar.Seq.Base.index (FStar.BitVector.logxor_vec any_result any_result)
;                               i =
;                             (FStar.Seq.Base.index any_result i <> FStar.Seq.Base.index any_result i)
;                         ) ==
;                         any_result ==>
;                         (forall (any_result: Prims.prop).
;                             (forall (i: Prims.nat).
;                                 i < n ==>
;                                 FStar.Seq.Base.index (FStar.BitVector.logxor_vec any_result
;                                       any_result)
;                                   i =
;                                 (FStar.Seq.Base.index any_result i <>
;                                 FStar.Seq.Base.index any_result i)) ==
;                             any_result ==>
;                             (forall (i: Prims.nat).
;                                 i < n ==>
;                                 FStar.Seq.Base.index (FStar.BitVector.logxor_vec any_result
;                                       any_result)
;                                   i =
;                                 (FStar.Seq.Base.index any_result i <>
;                                 FStar.Seq.Base.index any_result i)) /\
;                             (forall (pure_result: Prims.unit).
;                                 (forall (i: Prims.nat).
;                                     i < n ==>
;                                     FStar.Seq.Base.index (FStar.BitVector.logxor_vec any_result
;                                           any_result)
;                                       i =
;                                     (FStar.Seq.Base.index any_result i <>
;                                     FStar.Seq.Base.index any_result i)) ==>
;                                 (forall (i: Prims.nat).
;                                     i < n ==>
;                                     i <
;                                     FStar.Seq.Base.length (FStar.BitVector.logxor_vec (FStar.BitVector.logxor_vec
;                                               any_result
;                                               any_result)
;                                           any_result) /\
;                                     (forall (any_result: Prims.nat).
;                                         i == any_result ==>
;                                         (forall (any_result: Prims.bool).
;                                             FStar.Seq.Base.index (FStar.BitVector.logxor_vec (FStar.BitVector.logxor_vec
;                                                       any_result
;                                                       any_result)
;                                                   any_result)
;                                               i ==
;                                             any_result ==>
;                                             i < FStar.Seq.Base.length any_result /\
;                                             (forall (any_result: Prims.nat).
;                                                 i == any_result ==>
;                                                 (forall (any_result: Prims.bool).
;                                                     FStar.Seq.Base.index any_result i == any_result ==>
;                                                     i < FStar.Seq.Base.length any_result /\
;                                                     (forall (any_result: Prims.nat).
;                                                         i == any_result ==>
;                                                         (forall (any_result: Prims.bool).
;                                                             FStar.Seq.Base.index any_result i ==
;                                                             any_result ==>
;                                                             (forall (any_result: Prims.bool).
;                                                                 FStar.UInt.xor (FStar.Seq.Base.index
;                                                                       any_result
;                                                                       i)
;                                                                   (FStar.Seq.Base.index any_result i
;                                                                   ) ==
;                                                                 any_result ==>
;                                                                 i < FStar.Seq.Base.length any_result
;                                                             )))))))) /\
;                                 (forall (any_result: (_: Prims.nat -> Prims.GTot Prims.prop)).
;                                     (fun i ->
;                                         i < n ==>
;                                         FStar.Seq.Base.index (FStar.BitVector.logxor_vec (FStar.BitVector.logxor_vec
;                                                   any_result
;                                                   any_result)
;                                               any_result)
;                                           i =
;                                         FStar.UInt.xor (FStar.UInt.xor (FStar.Seq.Base.index any_result
;                                                   i)
;                                               (FStar.Seq.Base.index any_result i))
;                                           (FStar.Seq.Base.index any_result i)) ==
;                                     any_result ==>
;                                     (forall (any_result: Prims.prop).
;                                         (forall (i: Prims.nat).
;                                             {:pattern
; 
;                                               FStar.Seq.Base.index (FStar.BitVector.logxor_vec (FStar.BitVector.logxor_vec
;                                                         any_result
;                                                         any_result)
;                                                     any_result)
;                                                 i}
;                                             i < n ==>
;                                             FStar.Seq.Base.index (FStar.BitVector.logxor_vec (FStar.BitVector.logxor_vec
;                                                       any_result
;                                                       any_result)
;                                                   any_result)
;                                               i =
;                                             FStar.UInt.xor (FStar.UInt.xor (FStar.Seq.Base.index any_result
;                                                       i)
;                                                   (FStar.Seq.Base.index any_result i))
;                                               (FStar.Seq.Base.index any_result i)) ==
;                                         any_result ==>
;                                         (forall (i: Prims.nat).
;                                             {:pattern
; 
;                                               FStar.Seq.Base.index (FStar.BitVector.logxor_vec (FStar.BitVector.logxor_vec
;                                                         any_result
;                                                         any_result)
;                                                     any_result)
;                                                 i}
;                                             i < n ==>
;                                             FStar.Seq.Base.index (FStar.BitVector.logxor_vec (FStar.BitVector.logxor_vec
;                                                       any_result
;                                                       any_result)
;                                                   any_result)
;                                               i =
;                                             FStar.UInt.xor (FStar.UInt.xor (FStar.Seq.Base.index any_result
;                                                       i)
;                                                   (FStar.Seq.Base.index any_result i))
;                                               (FStar.Seq.Base.index any_result i)) /\
;                                         (forall (pure_result: Prims.unit).
;                                             (forall (i: Prims.nat).
;                                                 {:pattern
; 
;                                                   FStar.Seq.Base.index (FStar.BitVector.logxor_vec (FStar.BitVector.logxor_vec
;                                                             any_result
;                                                             any_result)
;                                                         any_result)
;                                                     i}
;                                                 i < n ==>
;                                                 FStar.Seq.Base.index (FStar.BitVector.logxor_vec (FStar.BitVector.logxor_vec
;                                                           any_result
;                                                           any_result)
;                                                       any_result)
;                                                   i =
;                                                 FStar.UInt.xor (FStar.UInt.xor (FStar.Seq.Base.index
;                                                           any_result
;                                                           i)
;                                                       (FStar.Seq.Base.index any_result i))
;                                                   (FStar.Seq.Base.index any_result i)) ==>
;                                             (forall (i: Prims.nat).
;                                                 i < n ==>
;                                                 i <
;                                                 FStar.Seq.Base.length (FStar.BitVector.logxor_vec (FStar.BitVector.logxor_vec
;                                                           any_result
;                                                           any_result)
;                                                       any_result) /\
;                                                 (forall (any_result: Prims.nat).
;                                                     i == any_result ==>
;                                                     (forall (any_result: Prims.bool).
;                                                         FStar.Seq.Base.index (FStar.BitVector.logxor_vec
;                                                               (FStar.BitVector.logxor_vec any_result
;                                                                   any_result)
;                                                               any_result)
;                                                           i ==
;                                                         any_result ==>
;                                                         i < FStar.Seq.Base.length any_result))) /\
;                                             (forall (any_result:
;                                                 (_: Prims.nat -> Prims.GTot Prims.prop)).
;                                                 (fun i ->
;                                                     i < n ==>
;                                                     FStar.Seq.Base.index (FStar.BitVector.logxor_vec
;                                                           (FStar.BitVector.logxor_vec any_result
;                                                               any_result)
;                                                           any_result)
;                                                       i =
;                                                     FStar.Seq.Base.index any_result i) ==
;                                                 any_result ==>
;                                                 (forall (any_result: Prims.prop).
;                                                     (forall (i: Prims.nat).
;                                                         i < n ==>
;                                                         FStar.Seq.Base.index (FStar.BitVector.logxor_vec
;                                                               (FStar.BitVector.logxor_vec any_result
;                                                                   any_result)
;                                                               any_result)
;                                                           i =
;                                                         FStar.Seq.Base.index any_result i) ==
;                                                     any_result ==>
;                                                     (forall (i: Prims.nat).
;                                                         i < n ==>
;                                                         FStar.Seq.Base.index (FStar.BitVector.logxor_vec
;                                                               (FStar.BitVector.logxor_vec any_result
;                                                                   any_result)
;                                                               any_result)
;                                                           i =
;                                                         FStar.Seq.Base.index any_result i) /\
;                                                     (forall (pure_result: Prims.unit).
;                                                         (forall (i: Prims.nat).
;                                                             i < n ==>
;                                                             FStar.Seq.Base.index (FStar.BitVector.logxor_vec
;                                                                   (FStar.BitVector.logxor_vec any_result
;                                                                       any_result)
;                                                                   any_result)
;                                                               i =
;                                                             FStar.Seq.Base.index any_result i) ==>
;                                                         FStar.Seq.Base.length (FStar.BitVector.logxor_vec
;                                                               (FStar.BitVector.logxor_vec any_result
;                                                                   any_result)
;                                                               any_result) =
;                                                         FStar.Seq.Base.length any_result /\
;                                                         (forall (i:
;                                                             Prims.nat
;                                                               { i <
;                                                                 FStar.Seq.Base.length (FStar.BitVector.logxor_vec
;                                                                       (FStar.BitVector.logxor_vec any_result
;                                                                           any_result)
;                                                                       any_result) }).
;                                                             {:pattern
; 
;                                                               FStar.Seq.Base.index (FStar.BitVector.logxor_vec
;                                                                     (FStar.BitVector.logxor_vec any_result
;                                                                         any_result)
;                                                                     any_result)
;                                                                 i;
;                                                               FStar.Seq.Base.index any_result i}
;                                                             FStar.Seq.Base.index (FStar.BitVector.logxor_vec
;                                                                   (FStar.BitVector.logxor_vec any_result
;                                                                       any_result)
;                                                                   any_result)
;                                                               i ==
;                                                             FStar.Seq.Base.index any_result i) /\
;                                                         (forall (pure_result: Prims.unit).
;                                                             FStar.Seq.Base.equal (FStar.BitVector.logxor_vec
;                                                                   (FStar.BitVector.logxor_vec any_result
;                                                                       any_result)
;                                                                   any_result)
;                                                               any_result ==>
;                                                             (n > 0 ==> n >= 0) /\
;                                                             (forall (any_result: Prims.pos).
;                                                                 n == any_result ==>
;                                                                 (forall (pure_result: Prims.unit).
;                                                                     a =
;                                                                     FStar.UInt.from_vec (FStar.UInt.to_vec
;                                                                           a) ==>
;                                                                     (n > 0 ==> n >= 0) /\
;                                                                     (forall (any_result: Prims.pos).
;                                                                         n == any_result ==>
;                                                                         (forall (pure_result:
;                                                                             Prims.unit).
;                                                                             b =
;                                                                             FStar.UInt.from_vec (FStar.UInt.to_vec
;                                                                                   b) ==>
;                                                                             p pure_result)))))))))))
;                             )))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let logxor_inv’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 (FStar.UInt.uint_t @x0))
       (HasType @x2 (FStar.UInt.uint_t @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(208,23-218,42)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.UInt.fsti(389,2-389,35); use=FStar.UInt.fst(208,23-218,42)
              (or
               label_2
               ;; def=FStar.UInt.fsti(389,2-389,35); use=FStar.UInt.fst(208,23-218,42)
               (= @x1 (FStar.UInt.logxor @x0 (FStar.UInt.logxor @x0 @x1 @x2) @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(208,23-218,42)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(208,23-218,42)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(208,23-218,42)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(208,23-218,42)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(208,23-218,42)
         (and
          (implies
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(208,23-218,42)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(206,16-206,17)
           (or
            label_3
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(208,23-218,42)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          (implies
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(208,23-218,42)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(206,16-206,17)
           (or
            label_4
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(208,23-218,42)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(208,23-218,42)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.pos)
              ;; def=FStar.UInt.fsti(181,17-181,18); use=FStar.UInt.fst(208,23-218,42)
              (= @x0 @x4))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(208,23-218,42)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 (FStar.BitVector.bv_t @x0))
                 ;; def=FStar.UInt.fst(209,6-209,19); use=FStar.UInt.fst(209,6-209,19)
                 (= (FStar.UInt.to_vec @x0 @x1) @x5))
                ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(208,23-218,42)
                (and
                 (implies
                  ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(209,22-218,42)
                  (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(206,16-206,17)
                  (or
                   label_5
                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(209,22-218,42)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 (implies
                  ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(208,23-218,42)
                  (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(206,16-206,17)
                  (or
                   label_6
                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(208,23-218,42)
                   (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(208,23-218,42)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.pos)
                     ;; def=FStar.UInt.fsti(181,17-181,18); use=FStar.UInt.fst(208,23-218,42)
                     (= @x0 @x6))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(208,23-218,42)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 (FStar.BitVector.bv_t @x0))
                        ;; def=FStar.UInt.fst(210,6-210,19); use=FStar.UInt.fst(210,6-210,19)
                        (= (FStar.UInt.to_vec @x0 @x2) @x7))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(208,23-218,42)
                       (and
                        ;; def=FStar.UInt.fst(208,23-218,42); use=FStar.UInt.fst(208,23-218,42)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 Prims.nat)
                            ;; def=FStar.UInt.fst(211,22-211,27); use=FStar.UInt.fst(211,22-211,27)
                            (< (BoxInt_proj_0 @x8) (BoxInt_proj_0 @x0)))
                           ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(211,22-211,90)
                           (and
                            ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(211,60-211,61)
                            (or
                             label_7
                             ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(211,60-211,61)
                             (<
                              (BoxInt_proj_0 @x8)
                              (BoxInt_proj_0
                               (FStar.Seq.Base.length
                                U_zero
                                Prims.bool
                                (FStar.BitVector.logxor_vec @x0 @x5 @x7)))))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(211,22-211,90)
                            (forall ((@x9 Term))
                             (! (implies
                               (and
                                (HasType @x9 Prims.nat)
                                ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.UInt.fst(211,22-211,90)
                                (= @x8 @x9))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(211,22-211,90)
                               (forall ((@x10 Term))
                                (! (implies
                                  (and
                                   (HasType @x10 Prims.bool)
                                   ;; def=FStar.UInt.fst(211,22-211,90); use=FStar.UInt.fst(211,22-211,90)
                                   (=
                                    (FStar.Seq.Base.index
                                     U_zero
                                     Prims.bool
                                     (FStar.BitVector.logxor_vec @x0 @x5 @x7)
                                     @x8)
                                    @x10))
                                  ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(211,22-211,90)
                                  (and
                                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(211,74-211,75)
                                   (or
                                    label_8
                                    ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(211,74-211,75)
                                    (<
                                     (BoxInt_proj_0 @x8)
                                     (BoxInt_proj_0 (FStar.Seq.Base.length U_zero Prims.bool @x5))))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(211,22-211,90)
                                   (forall ((@x11 Term))
                                    (! (implies
                                      (and
                                       (HasType @x11 Prims.nat)
                                       ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.UInt.fst(211,22-211,90)
                                       (= @x8 @x11))
                                      ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(211,22-211,90)
                                      (forall ((@x12 Term))
                                       (! (implies
                                         (and
                                          (HasType @x12 Prims.bool)
                                          ;; def=FStar.UInt.fst(211,22-211,90); use=FStar.UInt.fst(211,22-211,90)
                                          (= (FStar.Seq.Base.index U_zero Prims.bool @x5 @x8) @x12))
                                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(211,88-211,89)
                                         (or
                                          label_9
                                          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(211,88-211,89)
                                          (<
                                           (BoxInt_proj_0 @x8)
                                           (BoxInt_proj_0
                                            (FStar.Seq.Base.length U_zero Prims.bool @x7)))))
                                        :qid @query.11)))
                                     :qid @query.10))))
                                 :qid @query.9)))
                              :qid @query.8))))
                          :qid @query.7))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(208,23-218,42)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
                            ;; def=Prims.fst(264,55-264,56); use=FStar.UInt.fst(208,23-218,42)
                            (= (Tm_abs_b6df7946435f50db6a071882b7341e3e @x0 @x5 @x7) @x8))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(208,23-218,42)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 Prims.prop)
                               ;; def=Prims.fst(624,9-624,10); use=FStar.UInt.fst(208,23-218,42)
                               (=
                                (Prims.l_Forall
                                 U_zero
                                 Prims.nat
                                 (Tm_abs_b6df7946435f50db6a071882b7341e3e @x0 @x5 @x7))
                                @x9))
                              ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(211,2-211,5)
                              (and
                               ;; def=FStar.UInt.fst(211,5-211,91); use=FStar.UInt.fst(211,2-211,5)
                               (forall ((@x10 Term))
                                (! (implies
                                  (and
                                   (HasType @x10 Prims.nat)
                                   ;; def=FStar.UInt.fst(211,22-211,27); use=FStar.UInt.fst(211,2-211,5)
                                   (< (BoxInt_proj_0 @x10) (BoxInt_proj_0 @x0)))
                                  ;; def=FStar.UInt.fst(211,32-211,90); use=FStar.UInt.fst(211,2-211,5)
                                  (or
                                   label_10
                                   ;; def=FStar.UInt.fst(211,32-211,90); use=FStar.UInt.fst(211,2-211,5)
                                   (=
                                    (FStar.Seq.Base.index
                                     U_zero
                                     Prims.bool
                                     (FStar.BitVector.logxor_vec @x0 @x5 @x7)
                                     @x10)
                                    (Prims.op_disEquality
                                     Prims.bool
                                     (FStar.Seq.Base.index U_zero Prims.bool @x5 @x10)
                                     (FStar.Seq.Base.index U_zero Prims.bool @x7 @x10)))))
                                 :qid @query.14))
                               ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(211,2-211,5)
                               (forall ((@x10 Term))
                                (! (implies
                                  (and
                                   (HasType @x10 Prims.unit)
                                   ;; def=FStar.UInt.fst(211,5-211,91); use=FStar.UInt.fst(211,2-211,5)
                                   (forall ((@x11 Term))
                                    (! (implies
                                      (and
                                       (HasType @x11 Prims.nat)
                                       ;; def=FStar.UInt.fst(211,22-211,27); use=FStar.UInt.fst(211,2-211,5)
                                       (< (BoxInt_proj_0 @x11) (BoxInt_proj_0 @x0)))
                                      ;; def=FStar.UInt.fst(211,32-211,90); use=FStar.UInt.fst(211,2-211,5)
                                      (=
                                       (FStar.Seq.Base.index
                                        U_zero
                                        Prims.bool
                                        (FStar.BitVector.logxor_vec @x0 @x5 @x7)
                                        @x11)
                                       (Prims.op_disEquality
                                        Prims.bool
                                        (FStar.Seq.Base.index U_zero Prims.bool @x5 @x11)
                                        (FStar.Seq.Base.index U_zero Prims.bool @x7 @x11))))
                                     :qid @query.16)))
                                  ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(208,23-218,42)
                                  (and
                                   ;; def=FStar.UInt.fst(208,23-218,42); use=FStar.UInt.fst(208,23-218,42)
                                   (forall ((@x11 Term))
                                    (! (implies
                                      (and
                                       (HasType @x11 Prims.nat)
                                       ;; def=FStar.UInt.fst(213,4-213,9); use=FStar.UInt.fst(213,4-213,9)
                                       (< (BoxInt_proj_0 @x11) (BoxInt_proj_0 @x0)))
                                      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(213,4-215,76)
                                      (and
                                       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(213,55-213,56)
                                       (or
                                        label_11
                                        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(213,55-213,56)
                                        (<
                                         (BoxInt_proj_0 @x11)
                                         (BoxInt_proj_0
                                          (FStar.Seq.Base.length
                                           U_zero
                                           Prims.bool
                                           (FStar.BitVector.logxor_vec
                                            @x0
                                            (FStar.BitVector.logxor_vec @x0 @x5 @x7)
                                            @x7)))))
                                       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(213,4-215,76)
                                       (forall ((@x12 Term))
                                        (! (implies
                                          (and
                                           (HasType @x12 Prims.nat)
                                           ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.UInt.fst(213,4-215,76)
                                           (= @x11 @x12))
                                          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(213,4-215,76)
                                          (forall ((@x13 Term))
                                           (! (implies
                                             (and
                                              (HasType @x13 Prims.bool)
                                              ;; def=FStar.UInt.fst(213,4-215,76); use=FStar.UInt.fst(213,4-215,76)
                                              (=
                                               (FStar.Seq.Base.index
                                                U_zero
                                                Prims.bool
                                                (FStar.BitVector.logxor_vec
                                                 @x0
                                                 (FStar.BitVector.logxor_vec @x0 @x5 @x7)
                                                 @x7)
                                                @x11)
                                               @x13))
                                             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(213,4-215,76)
                                             (and
                                              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(213,79-213,80)
                                              (or
                                               label_12
                                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(213,79-213,80)
                                               (<
                                                (BoxInt_proj_0 @x11)
                                                (BoxInt_proj_0
                                                 (FStar.Seq.Base.length U_zero Prims.bool @x5))))
                                              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(213,4-215,76)
                                              (forall ((@x14 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x14 Prims.nat)
                                                  ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.UInt.fst(213,4-215,76)
                                                  (= @x11 @x14))
                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(213,4-215,76)
                                                 (forall ((@x15 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x15 Prims.bool)
                                                     ;; def=FStar.UInt.fsti(381,17-381,18); use=FStar.UInt.fst(213,4-215,76)
                                                     (=
                                                      (FStar.Seq.Base.index
                                                       U_zero
                                                       Prims.bool
                                                       @x5
                                                       @x11)
                                                      @x15))
                                                    ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(213,4-215,76)
                                                    (and
                                                     ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(214,78-214,79)
                                                     (or
                                                      label_13
                                                      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(214,78-214,79)
                                                      (<
                                                       (BoxInt_proj_0 @x11)
                                                       (BoxInt_proj_0
                                                        (FStar.Seq.Base.length U_zero Prims.bool @x7))))
                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(213,4-215,76)
                                                     (forall ((@x16 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x16 Prims.nat)
                                                         ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.UInt.fst(213,4-215,76)
                                                         (= @x11 @x16))
                                                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(213,4-215,76)
                                                        (forall ((@x17 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType @x17 Prims.bool)
                                                            ;; def=FStar.UInt.fsti(381,26-381,28); use=FStar.UInt.fst(213,4-215,76)
                                                            (=
                                                             (FStar.Seq.Base.index
                                                              U_zero
                                                              Prims.bool
                                                              @x7
                                                              @x11)
                                                             @x17))
                                                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(213,4-215,76)
                                                           (forall ((@x18 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType @x18 Prims.bool)
                                                               ;; def=FStar.UInt.fsti(381,17-381,18); use=FStar.UInt.fst(213,4-215,76)
                                                               (=
                                                                (FStar.UInt.xor
                                                                 (FStar.Seq.Base.index
                                                                  U_zero
                                                                  Prims.bool
                                                                  @x5
                                                                  @x11)
                                                                 (FStar.Seq.Base.index
                                                                  U_zero
                                                                  Prims.bool
                                                                  @x7
                                                                  @x11))
                                                                @x18))
                                                              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(215,73-215,74)
                                                              (or
                                                               label_14
                                                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(215,73-215,74)
                                                               (<
                                                                (BoxInt_proj_0 @x11)
                                                                (BoxInt_proj_0
                                                                 (FStar.Seq.Base.length
                                                                  U_zero
                                                                  Prims.bool
                                                                  @x7)))))
                                                             :qid @query.24)))
                                                          :qid @query.23)))
                                                       :qid @query.22))))
                                                   :qid @query.21)))
                                                :qid @query.20))))
                                            :qid @query.19)))
                                         :qid @query.18))))
                                     :qid @query.17))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(208,23-218,42)
                                   (forall ((@x11 Term))
                                    (! (implies
                                      (and
                                       (HasType @x11 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
                                       ;; def=Prims.fst(264,55-264,56); use=FStar.UInt.fst(208,23-218,42)
                                       (= (Tm_abs_f017a75888d65a09cfaef94aea724401 @x0 @x5 @x7) @x11))
                                      ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(208,23-218,42)
                                      (forall ((@x12 Term))
                                       (! (implies
                                         (and
                                          (HasType @x12 Prims.prop)
                                          ;; def=Prims.fst(624,9-624,10); use=FStar.UInt.fst(208,23-218,42)
                                          (=
                                           (Prims.l_Forall
                                            U_zero
                                            Prims.nat
                                            (Tm_abs_f017a75888d65a09cfaef94aea724401 @x0 @x5 @x7))
                                           @x12))
                                         ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(212,2-212,5)
                                         (and
                                          ;; def=FStar.UInt.fst(212,6-215,77); use=FStar.UInt.fst(212,2-212,5)
                                          (forall ((@x13 Term))
                                           (! (implies
                                             (and
                                              (HasType @x13 Prims.nat)
                                              ;; def=FStar.UInt.fst(213,4-213,9); use=FStar.UInt.fst(212,2-212,5)
                                              (< (BoxInt_proj_0 @x13) (BoxInt_proj_0 @x0)))
                                             ;; def=FStar.UInt.fst(213,14-215,76); use=FStar.UInt.fst(212,2-212,5)
                                             (or
                                              label_15
                                              ;; def=FStar.UInt.fst(213,14-215,76); use=FStar.UInt.fst(212,2-212,5)
                                              (=
                                               (FStar.Seq.Base.index
                                                U_zero
                                                Prims.bool
                                                (FStar.BitVector.logxor_vec
                                                 @x0
                                                 (FStar.BitVector.logxor_vec @x0 @x5 @x7)
                                                 @x7)
                                                @x13)
                                               (FStar.UInt.xor
                                                (FStar.UInt.xor
                                                 (FStar.Seq.Base.index U_zero Prims.bool @x5 @x13)
                                                 (FStar.Seq.Base.index U_zero Prims.bool @x7 @x13))
                                                (FStar.Seq.Base.index U_zero Prims.bool @x7 @x13)))))
                                            :pattern
                                             ((FStar.Seq.Base.index
                                               U_zero
                                               Prims.bool
                                               (FStar.BitVector.logxor_vec.fuel_instrumented
                                                ZFuel
                                                @x0
                                                (FStar.BitVector.logxor_vec.fuel_instrumented
                                                 ZFuel
                                                 @x0
                                                 @x5
                                                 @x7)
                                                @x7)
                                               @x13))
                                            :qid @query.27))
                                          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(212,2-212,5)
                                          (forall ((@x13 Term))
                                           (! (implies
                                             (and
                                              (HasType @x13 Prims.unit)
                                              ;; def=FStar.UInt.fst(212,6-215,77); use=FStar.UInt.fst(212,2-212,5)
                                              (forall ((@x14 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x14 Prims.nat)
                                                  ;; def=FStar.UInt.fst(213,4-213,9); use=FStar.UInt.fst(212,2-212,5)
                                                  (< (BoxInt_proj_0 @x14) (BoxInt_proj_0 @x0)))
                                                 ;; def=FStar.UInt.fst(213,14-215,76); use=FStar.UInt.fst(212,2-212,5)
                                                 (=
                                                  (FStar.Seq.Base.index
                                                   U_zero
                                                   Prims.bool
                                                   (FStar.BitVector.logxor_vec
                                                    @x0
                                                    (FStar.BitVector.logxor_vec @x0 @x5 @x7)
                                                    @x7)
                                                   @x14)
                                                  (FStar.UInt.xor
                                                   (FStar.UInt.xor
                                                    (FStar.Seq.Base.index U_zero Prims.bool @x5 @x14)
                                                    (FStar.Seq.Base.index U_zero Prims.bool @x7 @x14))
                                                   (FStar.Seq.Base.index U_zero Prims.bool @x7 @x14))))
                                                :pattern
                                                 ((FStar.Seq.Base.index
                                                   U_zero
                                                   Prims.bool
                                                   (FStar.BitVector.logxor_vec.fuel_instrumented
                                                    ZFuel
                                                    @x0
                                                    (FStar.BitVector.logxor_vec.fuel_instrumented
                                                     ZFuel
                                                     @x0
                                                     @x5
                                                     @x7)
                                                    @x7)
                                                   @x14))
                                                :qid @query.29)))
                                             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(208,23-218,42)
                                             (and
                                              ;; def=FStar.UInt.fst(208,23-218,42); use=FStar.UInt.fst(208,23-218,42)
                                              (forall ((@x14 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x14 Prims.nat)
                                                  ;; def=FStar.UInt.fst(216,23-216,28); use=FStar.UInt.fst(216,23-216,28)
                                                  (< (BoxInt_proj_0 @x14) (BoxInt_proj_0 @x0)))
                                                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(216,23-216,88)
                                                 (and
                                                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(216,74-216,75)
                                                  (or
                                                   label_16
                                                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(216,74-216,75)
                                                   (<
                                                    (BoxInt_proj_0 @x14)
                                                    (BoxInt_proj_0
                                                     (FStar.Seq.Base.length
                                                      U_zero
                                                      Prims.bool
                                                      (FStar.BitVector.logxor_vec
                                                       @x0
                                                       (FStar.BitVector.logxor_vec @x0 @x5 @x7)
                                                       @x7)))))
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(216,23-216,88)
                                                  (forall ((@x15 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x15 Prims.nat)
                                                      ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.UInt.fst(216,23-216,88)
                                                      (= @x14 @x15))
                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(216,23-216,88)
                                                     (forall ((@x16 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x16 Prims.bool)
                                                         ;; def=FStar.UInt.fst(216,23-216,88); use=FStar.UInt.fst(216,23-216,88)
                                                         (=
                                                          (FStar.Seq.Base.index
                                                           U_zero
                                                           Prims.bool
                                                           (FStar.BitVector.logxor_vec
                                                            @x0
                                                            (FStar.BitVector.logxor_vec @x0 @x5 @x7)
                                                            @x7)
                                                           @x14)
                                                          @x16))
                                                        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(216,87-216,88)
                                                        (or
                                                         label_17
                                                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.UInt.fst(216,87-216,88)
                                                         (<
                                                          (BoxInt_proj_0 @x14)
                                                          (BoxInt_proj_0
                                                           (FStar.Seq.Base.length
                                                            U_zero
                                                            Prims.bool
                                                            @x5)))))
                                                       :qid @query.32)))
                                                    :qid @query.31))))
                                                :qid @query.30))
                                              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(208,23-218,42)
                                              (forall ((@x14 Term))
                                               (! (implies
                                                 (and
                                                  (HasType
                                                   @x14
                                                   Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
                                                  ;; def=Prims.fst(264,55-264,56); use=FStar.UInt.fst(208,23-218,42)
                                                  (=
                                                   (Tm_abs_4daea45e6c3d03767e501d8e24f0632d
                                                    @x0
                                                    @x5
                                                    @x7)
                                                   @x14))
                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(208,23-218,42)
                                                 (forall ((@x15 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x15 Prims.prop)
                                                     ;; def=Prims.fst(624,9-624,10); use=FStar.UInt.fst(208,23-218,42)
                                                     (=
                                                      (Prims.l_Forall
                                                       U_zero
                                                       Prims.nat
                                                       (Tm_abs_4daea45e6c3d03767e501d8e24f0632d
                                                        @x0
                                                        @x5
                                                        @x7))
                                                      @x15))
                                                    ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(216,2-216,5)
                                                    (and
                                                     ;; def=FStar.UInt.fst(216,6-216,89); use=FStar.UInt.fst(216,2-216,5)
                                                     (forall ((@x16 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x16 Prims.nat)
                                                         ;; def=FStar.UInt.fst(216,23-216,28); use=FStar.UInt.fst(216,2-216,5)
                                                         (< (BoxInt_proj_0 @x16) (BoxInt_proj_0 @x0)))
                                                        ;; def=FStar.UInt.fst(216,33-216,88); use=FStar.UInt.fst(216,2-216,5)
                                                        (or
                                                         label_18
                                                         ;; def=FStar.UInt.fst(216,33-216,88); use=FStar.UInt.fst(216,2-216,5)
                                                         (=
                                                          (FStar.Seq.Base.index
                                                           U_zero
                                                           Prims.bool
                                                           (FStar.BitVector.logxor_vec
                                                            @x0
                                                            (FStar.BitVector.logxor_vec @x0 @x5 @x7)
                                                            @x7)
                                                           @x16)
                                                          (FStar.Seq.Base.index
                                                           U_zero
                                                           Prims.bool
                                                           @x5
                                                           @x16))))
                                                       :qid @query.35))
                                                     ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(216,2-216,5)
                                                     (forall ((@x16 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x16 Prims.unit)
                                                         ;; def=FStar.UInt.fst(216,6-216,89); use=FStar.UInt.fst(216,2-216,5)
                                                         (forall ((@x17 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType @x17 Prims.nat)
                                                             ;; def=FStar.UInt.fst(216,23-216,28); use=FStar.UInt.fst(216,2-216,5)
                                                             (<
                                                              (BoxInt_proj_0 @x17)
                                                              (BoxInt_proj_0 @x0)))
                                                            ;; def=FStar.UInt.fst(216,33-216,88); use=FStar.UInt.fst(216,2-216,5)
                                                            (=
                                                             (FStar.Seq.Base.index
                                                              U_zero
                                                              Prims.bool
                                                              (FStar.BitVector.logxor_vec
                                                               @x0
                                                               (FStar.BitVector.logxor_vec
                                                                @x0
                                                                @x5
                                                                @x7)
                                                               @x7)
                                                              @x17)
                                                             (FStar.Seq.Base.index
                                                              U_zero
                                                              Prims.bool
                                                              @x5
                                                              @x17)))
                                                           :qid @query.37)))
                                                        ;; def=Prims.fst(409,29-409,97); use=FStar.UInt.fst(217,6-217,20)
                                                        (and
                                                         ;; def=FStar.Seq.Base.fsti(177,16-177,37); use=FStar.UInt.fst(217,6-217,20)
                                                         (or
                                                          label_19
                                                          ;; def=FStar.Seq.Base.fsti(177,16-177,37); use=FStar.UInt.fst(217,6-217,20)
                                                          (=
                                                           (FStar.Seq.Base.length
                                                            U_zero
                                                            Prims.bool
                                                            (FStar.BitVector.logxor_vec
                                                             @x0
                                                             (FStar.BitVector.logxor_vec @x0 @x5 @x7)
                                                             @x7))
                                                           (FStar.Seq.Base.length
                                                            U_zero
                                                            Prims.bool
                                                            @x5)))
                                                         ;; def=FStar.Seq.Base.fsti(178,18-178,114); use=FStar.UInt.fst(217,6-217,20)
                                                         (forall ((@x17 Term))
                                                          (! (implies
                                                            (HasType
                                                             @x17
                                                             (Tm_refine_cad557f19270a3fdff66371b67b806eb
                                                              @x0
                                                              @x5
                                                              @x7))
                                                            ;; def=FStar.Seq.Base.fsti(178,87-178,113); use=FStar.UInt.fst(217,6-217,20)
                                                            (or
                                                             label_20
                                                             ;; def=FStar.Seq.Base.fsti(178,87-178,113); use=FStar.UInt.fst(217,6-217,20)
                                                             (=
                                                              (FStar.Seq.Base.index
                                                               U_zero
                                                               Prims.bool
                                                               (FStar.BitVector.logxor_vec
                                                                @x0
                                                                (FStar.BitVector.logxor_vec
                                                                 @x0
                                                                 @x5
                                                                 @x7)
                                                                @x7)
                                                               @x17)
                                                              (FStar.Seq.Base.index
                                                               U_zero
                                                               Prims.bool
                                                               @x5
                                                               @x17))))
                                                           :pattern
                                                            ((FStar.Seq.Base.index
                                                              U_zero
                                                              Prims.bool
                                                              (FStar.BitVector.logxor_vec.fuel_instrumented
                                                               ZFuel
                                                               @x0
                                                               (FStar.BitVector.logxor_vec.fuel_instrumented
                                                                ZFuel
                                                                @x0
                                                                @x5
                                                                @x7)
                                                               @x7)
                                                              @x17)
                                                             (FStar.Seq.Base.index
                                                              U_zero
                                                              Prims.bool
                                                              @x5
                                                              @x17))
                                                           :qid @query.38))
                                                         ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(217,6-217,20)
                                                         (forall ((@x17 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType @x17 Prims.unit)
                                                             ;; def=FStar.Seq.Base.fsti(179,14-179,27); use=FStar.UInt.fst(217,6-217,20)
                                                             (Valid
                                                              ;; def=FStar.Seq.Base.fsti(179,14-179,27); use=FStar.UInt.fst(217,6-217,20)
                                                              (FStar.Seq.Base.equal
                                                               U_zero
                                                               Prims.bool
                                                               (FStar.BitVector.logxor_vec
                                                                @x0
                                                                (FStar.BitVector.logxor_vec
                                                                 @x0
                                                                 @x5
                                                                 @x7)
                                                                @x7)
                                                               @x5)))
                                                            ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(208,23-218,42)
                                                            (and
                                                             (implies
                                                              ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(208,23-218,42)
                                                              (>
                                                               (BoxInt_proj_0 @x0)
                                                               (BoxInt_proj_0 (BoxInt 0)))
                                                              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(206,16-206,17)
                                                              (or
                                                               label_21
                                                               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(208,23-218,42)
                                                               (>=
                                                                (BoxInt_proj_0 @x0)
                                                                (BoxInt_proj_0 (BoxInt 0)))))
                                                             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(208,23-218,42)
                                                             (forall ((@x18 Term))
                                                              (! (implies
                                                                (and
                                                                 (HasType @x18 Prims.pos)
                                                                 ;; def=FStar.UInt.fsti(203,24-203,25); use=FStar.UInt.fst(208,23-218,42)
                                                                 (= @x0 @x18))
                                                                ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(218,2-218,19)
                                                                (forall ((@x19 Term))
                                                                 (! (implies
                                                                   (and
                                                                    (HasType @x19 Prims.unit)
                                                                    ;; def=FStar.UInt.fsti(204,33-204,60); use=FStar.UInt.fst(218,2-218,19)
                                                                    (=
                                                                     @x1
                                                                     (FStar.UInt.from_vec
                                                                      @x0
                                                                      (FStar.UInt.to_vec @x0 @x1))))
                                                                   ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fst(208,23-218,42)
                                                                   (and
                                                                    (implies
                                                                     ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(208,23-218,42)
                                                                     (>
                                                                      (BoxInt_proj_0 @x0)
                                                                      (BoxInt_proj_0 (BoxInt 0)))
                                                                     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(206,16-206,17)
                                                                     (or
                                                                      label_22
                                                                      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(208,23-218,42)
                                                                      (>=
                                                                       (BoxInt_proj_0 @x0)
                                                                       (BoxInt_proj_0 (BoxInt 0)))))
                                                                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fst(208,23-218,42)
                                                                    (forall ((@x20 Term))
                                                                     (! (implies
                                                                       (and
                                                                        (HasType @x20 Prims.pos)
                                                                        ;; def=FStar.UInt.fsti(203,24-203,25); use=FStar.UInt.fst(208,23-218,42)
                                                                        (= @x0 @x20))
                                                                       ;; def=Prims.fst(409,36-409,97); use=FStar.UInt.fst(218,23-218,40)
                                                                       (forall ((@x21 Term))
                                                                        (! (implies
                                                                          (and
                                                                           (HasType @x21 Prims.unit)
                                                                           ;; def=FStar.UInt.fsti(204,33-204,60); use=FStar.UInt.fst(218,23-218,40)
                                                                           (=
                                                                            @x2
                                                                            (FStar.UInt.from_vec
                                                                             @x0
                                                                             (FStar.UInt.to_vec
                                                                              @x0
                                                                              @x2))))
                                                                          ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(218,23-218,40)
                                                                          (Valid
                                                                           ;; def=Prims.fst(409,83-409,96); use=FStar.UInt.fst(218,23-218,40)
                                                                           (ApplyTT @x3 @x21)))
                                                                         :qid @query.43)))
                                                                      :qid @query.42))))
                                                                  :qid @query.41)))
                                                               :qid @query.40))))
                                                           :qid @query.39))))
                                                       :qid @query.36))))
                                                   :qid @query.34)))
                                                :qid @query.33))))
                                            :qid @query.28))))
                                        :qid @query.26)))
                                     :qid @query.25))))
                                 :qid @query.15))))
                             :qid @query.13)))
                          :qid @query.12))))
                      :qid @query.6)))
                   :qid @query.5))))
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
(echo "label_22")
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

; QUERY ID: (FStar.UInt.logxor_inv, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n: Prims.pos).
;   (n > 0 ==> n >= 0) /\
;   (forall (a: FStar.UInt.uint_t n).
;       (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;       n > 0 ==> n >= 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let logxor_inv’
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
      (HasType @x0 Prims.pos)
      (and
       (implies
        ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(208,23-218,42)
        (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(206,16-206,17)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(208,23-218,42)
         (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t @x0))
           ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fst(208,23-218,42)
           (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(206,16-206,17)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fst(208,23-218,42)
           (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logxor_inv, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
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
 (! ;; def=FStar.UInt.fsti(391,62-392,31); use=FStar.UInt.fsti(391,62-391,67)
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
; Encoding query formula : (forall (n: Prims.pos).
;     (n > 0 ==> n >= 0) /\
;     (forall (a: FStar.UInt.uint_t n).
;         (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *)
;         n > 0 ==> n >= 0)) /\
; (forall (n: Prims.pos)
;     (a: FStar.UInt.uint_t n)
;     (b: FStar.UInt.uint_t n)
;     (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *)
;     (n > 0 ==> n >= 0) /\
;     (forall (any_result: Prims.pos).
;         n == any_result ==>
;         (forall (any_result: Type0).
;             FStar.UInt.uint_t n == any_result ==> Prims.hasEq (FStar.UInt.uint_t n))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt.logxor_neq_nonzero’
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
   ;; def=FStar.UInt.fsti(391,0-392,31); use=FStar.UInt.fsti(391,0-392,31)
   (and
    ;; def=FStar.UInt.fsti(391,0-392,31); use=FStar.UInt.fsti(391,0-392,31)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Prims.pos)
       ;; def=FStar.UInt.fsti(391,0-392,31); use=FStar.UInt.fsti(391,0-392,31)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(391,43-391,44)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(391,43-391,44)
         (or
          label_1
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(391,43-391,44)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=FStar.UInt.fsti(391,0-392,31); use=FStar.UInt.fsti(391,0-392,31)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (FStar.UInt.uint_t @x0))
            ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(391,57-391,58)
            (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(391,57-391,58)
           (or
            label_2
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(391,57-391,58)
            (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
          :qid @query.1))))
      :qid @query))
    ;; def=FStar.UInt.fsti(391,0-392,31); use=FStar.UInt.fsti(391,0-392,31)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x0 Prims.pos)
        (HasType @x1 (FStar.UInt.uint_t @x0))
        (HasType @x2 (FStar.UInt.uint_t @x0))
        (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt.fsti(392,3-392,31)
       (and
        (implies
         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt.fsti(392,3-392,31)
         (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(391,43-391,44)
         (or
          label_3
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt.fsti(392,3-392,31)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(392,3-392,31)
        (forall ((@x4 Term))
         (! (implies
           (and
            (HasType @x4 Prims.pos)
            ;; def=FStar.UInt.fsti(53,13-391,26); use=FStar.UInt.fsti(392,3-392,31)
            (= @x0 @x4))
           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt.fsti(392,3-392,31)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 (Tm_type U_zero))
               ;; def=Prims.fst(562,37-562,43); use=FStar.UInt.fsti(392,4-392,8)
               (= (FStar.UInt.uint_t @x0) @x5))
              ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(392,4-392,5)
              (or
               label_4
               ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(392,4-392,5)
               (Valid
                ;; def=Prims.fst(90,23-90,30); use=FStar.UInt.fsti(392,4-392,5)
                (Prims.hasEq U_zero (FStar.UInt.uint_t @x0)))))
             :qid @query.4)))
          :qid @query.3))))
      :qid @query.2))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.UInt.logxor_neq_nonzero, 1)
; STATUS: unsat
