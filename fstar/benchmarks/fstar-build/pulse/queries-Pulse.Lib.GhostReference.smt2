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
(declare-fun FStar.PCM.Mkpcm (Universe Term Term Term Term Term Term Term) Term)
; Constructor
(declare-fun FStar.PCM.Mkpcm_ (Universe Term Term Term Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@0 (Term) Universe)
; Projector
(declare-fun FStar.PCM.Mkpcm_@a (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@assoc (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@assoc_r (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@comm (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@is_unit (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@p (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@refine (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@0 (Term) Universe)
; Projector
(declare-fun FStar.PCM.Mkpcm__@a (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@composable (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@one (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@op (Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__composable (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__composable@tok (Universe) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__one (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__op (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__op@tok (Universe) Term)
(declare-fun FStar.PCM.lem_assoc_l (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_assoc_r (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_commutative (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_is_unit (Universe Term Term) Term)
; Constructor
(declare-fun FStar.PCM.pcm (Universe Term) Term)
; token
(declare-fun FStar.PCM.pcm@tok (Universe) Term)
; Constructor
(declare-fun FStar.PCM.pcm_ (Universe Term) Term)
; token
(declare-fun FStar.PCM.pcm_@tok (Universe) Term)
(declare-fun FStar.PCM.symrel (Universe Term) Term)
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
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Real.one (Dummy_sort) Term)
(declare-fun FStar.Real.op_Greater_Dot (Term Term) Term)
(declare-fun FStar.Real.op_Less_Equals_Dot (Term Term) Term)
(declare-fun FStar.Real.op_Plus_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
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
(declare-fun FStar.Tactics.V2.Derived.Goal_not_trivial () Term)
; Constructor base
(declare-fun FStar.Tactics.V2.Derived.Goal_not_trivial@base () Term)
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d (Term) Term)
(declare-fun Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da (Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.op_Star_Star (Term Term) Term)
(declare-fun Pulse.Lib.Core.pure (Term) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
(declare-fun Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref () Term)
(declare-fun Pulse.Lib.GhostPCMReference.ghost_pcm_ref (Universe Term Term) Term)
(declare-fun Pulse.Lib.GhostPCMReference.gref (Universe Term Term) Term)
(declare-fun Pulse.Lib.GhostPCMReference.pts_to (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.GhostReference.pts_to (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.GhostReference.ref (Universe Term) Term)
(declare-fun Pulse.Lib.PCM.Fraction.composable (Universe Term) Term)
(declare-fun Pulse.Lib.PCM.Fraction.composable@tok (Universe) Term)
(declare-fun Pulse.Lib.PCM.Fraction.compose (Universe Term Term Term) Term)
(declare-fun Pulse.Lib.PCM.Fraction.compose@tok (Universe) Term)
(declare-fun Pulse.Lib.PCM.Fraction.fractional (Universe Term) Term)
(declare-fun Pulse.Lib.PCM.Fraction.pcm_frac (Universe Term) Term)
(declare-fun Pulse.Lib.PCM.Fraction.perm_ok (Term) Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
(declare-fun Tm_abs_07d5acbc985147da0cee56f1b0e3f91c (Universe Term) Term)
(declare-fun Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac (Universe Term) Term)
(declare-fun Tm_abs_4d3ba44f7e19b27b2f5e7c5830328277 (Universe Term) Term)
(declare-fun Tm_abs_c0f00936dc2bba6ae112272ee018b263 (Universe Term) Term)
(declare-fun Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 (Universe Term) Term)
(declare-fun Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 (Universe Term) Term)
; _: fractional a -> Prims.prop
(declare-fun Tm_arrow_261547a6f0b679477df69b0d911435bb (Universe Term) Term)
; FStar.PCM.symrel (fractional a)
(declare-fun Tm_arrow_31405862dd3da9cd5a37802606b83bf1 (Universe) Term)
; x: a -> y: a -> z: a{p.composable y z /\ p.composable x (p.op y z)}   -> FStar.Pervasives.Lemma     (ensures p.composable x y /\ p.composable (p.op x y) z /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d (Term Universe Term) Term)
; x: a -> FStar.Pervasives.Lemma (ensures p.composable x p.one /\ p.op x p.one == x)
(declare-fun Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e (Term Universe Term) Term)
; f0: fractional a -> f1: fractional a {composable f0 f1} -> fractional a
(declare-fun Tm_arrow_68eb49983b98293f29fd2345005573ce (Universe) Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; projectee: pcm' a -> x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_b3fac581c29dc335883c32c911e60a35 (Universe) Term)
; f0: fractional a -> f1: fractional a -> Prims.prop
(declare-fun Tm_arrow_c6088ecbaed1a835a4e997b6fa556488 (Universe Term) Term)
; projectee: pcm' a -> symrel a
(declare-fun Tm_arrow_c71e8e57f344346f459228466fb8d275 (Universe) Term)
; x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_da5936f5874c2d80cb185c7556127efb (Term Universe Term) Term)
; x: a -> y: a{p.composable x y} -> FStar.Pervasives.Lemma (ensures p.op x y == p.op y x)
(declare-fun Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d (Term Universe Term) Term)
; x: a -> y: a -> z: a{p.composable x y /\ p.composable (p.op x y) z}   -> FStar.Pervasives.Lemma     (ensures p.composable y z /\ p.composable x (p.op y z) /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_e14da214a54226494910be7e049c0cf9 (Term Universe Term) Term)
; x: a -> y: a{composable x y} -> a
(declare-fun Tm_arrow_e1534e83cb62e69f328ebb02235e963c (Term Universe Term) Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_008234c63858379db49cc5ea2545247b (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_0c9cc7066f159da9f2304f36bc009670 (Universe Term Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a423178f66df7d3425e096326839d148 (Universe Term Term) Term)
(declare-fun Tm_refine_b12092c65c1c48799fb8f0642b431935 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b8db5a672f5081a8d8af76d8f5919128 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db (Universe Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_e999f29571cb29862018b18f47c1eeaf (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca (Universe Term Term Term Term Term) Term)
; Discriminator definition
(define-fun is-FStar.PCM.Mkpcm ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 167)
  (=
   __@x0
   (FStar.PCM.Mkpcm
    (FStar.PCM.Mkpcm_@0 __@x0)
    (FStar.PCM.Mkpcm_@a __@x0)
    (FStar.PCM.Mkpcm_@p __@x0)
    (FStar.PCM.Mkpcm_@comm __@x0)
    (FStar.PCM.Mkpcm_@assoc __@x0)
    (FStar.PCM.Mkpcm_@assoc_r __@x0)
    (FStar.PCM.Mkpcm_@is_unit __@x0)
    (FStar.PCM.Mkpcm_@refine __@x0)))))
; Discriminator definition
(define-fun is-FStar.PCM.Mkpcm_ ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 116)
  (=
   __@x0
   (FStar.PCM.Mkpcm_
    (FStar.PCM.Mkpcm__@0 __@x0)
    (FStar.PCM.Mkpcm__@a __@x0)
    (FStar.PCM.Mkpcm__@composable __@x0)
    (FStar.PCM.Mkpcm__@op __@x0)
    (FStar.PCM.Mkpcm__@one __@x0)))))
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
(define-fun is-FStar.Stubs.Tactics.Common.NotAListLiteral ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 102) (= __@x0 FStar.Stubs.Tactics.Common.NotAListLiteral)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.SKIP ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 117) (= __@x0 FStar.Stubs.Tactics.Common.SKIP)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.Stop ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 121) (= __@x0 FStar.Stubs.Tactics.Common.Stop)))
; Discriminator definition
(define-fun is-FStar.Tactics.V2.Derived.Goal_not_trivial ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 112) (= __@x0 FStar.Tactics.V2.Derived.Goal_not_trivial)))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.composable @u0 @x1)
     (ApplyTT (Pulse.Lib.PCM.Fraction.composable@tok @u0) @x1))
    :pattern ((Pulse.Lib.PCM.Fraction.composable @u0 @x1))
    :qid @kick_partial_app_17690559cc635d203599e7fd8dc73759))
  :named @kick_partial_app_17690559cc635d203599e7fd8dc73759))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_2870b230c3e9534d3ffbcbc3038ff224))
  :named @kick_partial_app_2870b230c3e9534d3ffbcbc3038ff224))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_335fda1b48d36a3424186cffa635ae8d))
  :named @kick_partial_app_335fda1b48d36a3424186cffa635ae8d))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_436db091fc4b2d56197d3841696181df))
  :named @kick_partial_app_436db091fc4b2d56197d3841696181df))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_45afe2678f3414e63b2e7eb69ecddacc))
  :named @kick_partial_app_45afe2678f3414e63b2e7eb69ecddacc))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_6fa2ebc6a9c778cf6b31ffddfc3e3608))
  :named @kick_partial_app_6fa2ebc6a9c778cf6b31ffddfc3e3608))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3)
     (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok @u0) @x1) @x2) @x3))
    :pattern ((Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_76a6535d8b431bb9c0bfc4070ef29b2f))
  :named @kick_partial_app_76a6535d8b431bb9c0bfc4070ef29b2f))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_771bb4582ca119ee2ee1395d0ea2d5ee))
  :named @kick_partial_app_771bb4582ca119ee2ee1395d0ea2d5ee))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_95fe4ee9ca85a4800072dfe9b58cae5f))
  :named @kick_partial_app_95fe4ee9ca85a4800072dfe9b58cae5f))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_9ccdf930e1b77ca6b448205da2711b53))
  :named @kick_partial_app_9ccdf930e1b77ca6b448205da2711b53))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_aee537126468f833ff30cc07777b2d2f))
  :named @kick_partial_app_aee537126468f833ff30cc07777b2d2f))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_b1d19268ee005db70d79125407c35261))
  :named @kick_partial_app_b1d19268ee005db70d79125407c35261))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_c5d68eb3438047083f46dbafca626914))
  :named @kick_partial_app_c5d68eb3438047083f46dbafca626914))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.composable; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_c7c6d078d7716cd3715265ca8fa0ce55))
  :named @kick_partial_app_c7c6d078d7716cd3715265ca8fa0ce55))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_dcc9b456bd5f232a4b591bc61d6d90f8))
  :named @kick_partial_app_dcc9b456bd5f232a4b591bc61d6d90f8))
; interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 @x1)
          (HasType @x6 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u2 @x1 @x3 @x5 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u2 @x1 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d.2))
      ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
  :named FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
; interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,18-65,27); use=FStar.PCM.fst(63,4-65,27)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(62,18-65,27); use=FStar.PCM.fst(63,4-65,27)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u2 @x1 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
  :named FStar.PCM_interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
; interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u1))
     (and
      ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm_ @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x2 @u1 @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
  :named FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
; interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u1))
     (and
      ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm_ @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) (FStar.PCM.symrel @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275))
  :named FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275))
; interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x1 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
  :named FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
; interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x1 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u2 @x1 @x3 @x4 @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
  :named FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
; interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 @x1)
          (HasType @x6 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u2 @x1 @x3 @x4 @x5)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Tm_refine_008234c63858379db49cc5ea2545247b @u2 @x1 @x3 @x5 @x6 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9.2))
      ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9))
  :named FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9))
; interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
  :named FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
; interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,12-24,44); use=FStar.PCM.fst(24,30-24,44)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2))
     (and
      ;; def=FStar.PCM.fst(24,12-24,44); use=FStar.PCM.fst(24,30-24,44)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(24,12-24,44); use=FStar.PCM.fst(24,30-24,44)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2)))
    :qid FStar.PCM_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named FStar.PCM_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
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
; interpretation_Tm_arrow_261547a6f0b679477df69b0d911435bb
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(25,27-25,41); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_261547a6f0b679477df69b0d911435bb @u1 @x2))
     (and
      ;; def=Pulse.Lib.PCM.Fraction.fst(25,27-25,41); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Pulse.Lib.PCM.Fraction.fractional @u1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_261547a6f0b679477df69b0d911435bb.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_261547a6f0b679477df69b0d911435bb @u1 @x2)))
    :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_261547a6f0b679477df69b0d911435bb))
  :named Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_261547a6f0b679477df69b0d911435bb))
; interpretation_Tm_arrow_31405862dd3da9cd5a37802606b83bf1
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-25,41); use=Pulse.Lib.PCM.Fraction.fst(25,16-25,41)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_31405862dd3da9cd5a37802606b83bf1 @u1))
     (and
      ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-25,41); use=Pulse.Lib.PCM.Fraction.fst(25,16-25,41)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_type @u1))
         (HasType
          (ApplyTT @x0 @x2)
          (FStar.PCM.symrel @u1 (Pulse.Lib.PCM.Fraction.fractional @u1 @x2))))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_31405862dd3da9cd5a37802606b83bf1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_31405862dd3da9cd5a37802606b83bf1 @u1)))
    :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_31405862dd3da9cd5a37802606b83bf1))
  :named Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_31405862dd3da9cd5a37802606b83bf1))
; interpretation_Tm_arrow_68eb49983b98293f29fd2345005573ce
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-31,83); use=Pulse.Lib.PCM.Fraction.fst(31,13-31,83)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_68eb49983b98293f29fd2345005573ce @u1))
     (and
      ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-31,83); use=Pulse.Lib.PCM.Fraction.fst(31,13-31,83)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.Lib.PCM.Fraction.fractional @u1 @x2))
          (HasType @x4 (Tm_refine_a423178f66df7d3425e096326839d148 @u1 @x2 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (Pulse.Lib.PCM.Fraction.fractional @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_68eb49983b98293f29fd2345005573ce.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-31,83); use=Pulse.Lib.PCM.Fraction.fst(31,13-31,83)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_68eb49983b98293f29fd2345005573ce.2))
      ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-31,83); use=Pulse.Lib.PCM.Fraction.fst(31,13-31,83)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Pulse.Lib.PCM.Fraction.fractional @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_68eb49983b98293f29fd2345005573ce.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_68eb49983b98293f29fd2345005573ce @u1)))
    :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_68eb49983b98293f29fd2345005573ce))
  :named Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_68eb49983b98293f29fd2345005573ce))
; interpretation_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(26,13-26,25); use=Pulse.Lib.PCM.Fraction.fst(26,13-26,25)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c6088ecbaed1a835a4e997b6fa556488 @u1 @x2))
     (and
      ;; def=Pulse.Lib.PCM.Fraction.fst(26,13-26,25); use=Pulse.Lib.PCM.Fraction.fst(26,13-26,25)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (Pulse.Lib.PCM.Fraction.fractional @u1 @x2))
          (HasType @x4 (Pulse.Lib.PCM.Fraction.fractional @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.PCM.Fraction.fst(26,13-26,25); use=Pulse.Lib.PCM.Fraction.fst(26,13-26,25)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Pulse.Lib.PCM.Fraction.fractional @u1 @x2))
         (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c6088ecbaed1a835a4e997b6fa556488 @u1 @x2)))
    :qid Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488))
  :named Pulse.Lib.PCM.Fraction_interpretation_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488))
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
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= 167 (Term_constr_id (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid constructor_distinct_FStar.PCM.Mkpcm))
  :named constructor_distinct_FStar.PCM.Mkpcm))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 116 (Term_constr_id (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.PCM.Mkpcm_))
  :named constructor_distinct_FStar.PCM.Mkpcm_))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 158 (Term_constr_id (FStar.PCM.pcm @u0 @x1)))
    :pattern ((FStar.PCM.pcm @u0 @x1))
    :qid constructor_distinct_FStar.PCM.pcm))
  :named constructor_distinct_FStar.PCM.pcm))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 106 (Term_constr_id (FStar.PCM.pcm_ @u0 @x1)))
    :pattern ((FStar.PCM.pcm_ @u0 @x1))
    :qid constructor_distinct_FStar.PCM.pcm_))
  :named constructor_distinct_FStar.PCM.pcm_))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 125 (Term_constr_id (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple2))
  :named constructor_distinct_FStar.Pervasives.Native.tuple2))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.PCM.pcm @u1 @x9))
     (and
      (HasTypeFuel @u0 @x9 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.pcm_ @u1 @x9))
      (HasTypeFuel @u0 @x4 (FStar.PCM.lem_commutative @u1 @x9 @x3))
      (HasTypeFuel @u0 @x5 (FStar.PCM.lem_assoc_l @u1 @x9 @x3))
      (HasTypeFuel @u0 @x6 (FStar.PCM.lem_assoc_r @u1 @x9 @x3))
      (HasTypeFuel @u0 @x7 (FStar.PCM.lem_is_unit @u1 @x9 @x3))
      (HasTypeFuel @u0 @x8 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x9 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (FStar.PCM.pcm @u1 @x9)))
    :qid data_elim_FStar.PCM.Mkpcm))
  :named data_elim_FStar.PCM.Mkpcm))
; data constructor typing elim
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.symrel @u1 @x6))
      (HasTypeFuel @u0 @x4 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x6 @u1 @x3))
      (HasTypeFuel @u0 @x5 @x6)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6)))
    :qid data_elim_FStar.PCM.Mkpcm_))
  :named data_elim_FStar.PCM.Mkpcm_))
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
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.pcm_ @u1 @x2))
      (HasTypeFuel @u0 @x4 (FStar.PCM.lem_commutative @u1 @x2 @x3))
      (HasTypeFuel @u0 @x5 (FStar.PCM.lem_assoc_l @u1 @x2 @x3))
      (HasTypeFuel @u0 @x6 (FStar.PCM.lem_assoc_r @u1 @x2 @x3))
      (HasTypeFuel @u0 @x7 (FStar.PCM.lem_is_unit @u1 @x2 @x3))
      (HasTypeFuel @u0 @x8 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1)))
     (HasTypeFuel @u0 (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8) (FStar.PCM.pcm @u1 @x2)))
    :pattern
     ((HasTypeFuel @u0 (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8) (FStar.PCM.pcm @u1 @x2)))
    :qid data_typing_intro_FStar.PCM.Mkpcm@tok))
  :named data_typing_intro_FStar.PCM.Mkpcm@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.symrel @u1 @x2))
      (HasTypeFuel @u0 @x4 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x2 @u1 @x3))
      (HasTypeFuel @u0 @x5 @x2))
     (HasTypeFuel @u0 (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x2)))
    :qid data_typing_intro_FStar.PCM.Mkpcm_@tok))
  :named data_typing_intro_FStar.PCM.Mkpcm_@tok))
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.PCM.lem_assoc_l
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,4-41,15); use=FStar.PCM.fst(41,4-41,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.lem_assoc_l @u0 @x1 @x2) (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_assoc_l @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_assoc_l))
  :named equation_FStar.PCM.lem_assoc_l))
; Equation for FStar.PCM.lem_assoc_r
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,4-51,15); use=FStar.PCM.fst(51,4-51,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.lem_assoc_r @u0 @x1 @x2) (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_assoc_r @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_assoc_r))
  :named equation_FStar.PCM.lem_assoc_r))
; Equation for FStar.PCM.lem_commutative
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,4-35,19); use=FStar.PCM.fst(35,4-35,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.lem_commutative @u0 @x1 @x2)
     (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_commutative @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_commutative))
  :named equation_FStar.PCM.lem_commutative))
; Equation for FStar.PCM.lem_is_unit
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,4-62,15); use=FStar.PCM.fst(62,4-62,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.lem_is_unit @u0 @x1 @x2) (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_is_unit @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_is_unit))
  :named equation_FStar.PCM.lem_is_unit))
; Equation for FStar.PCM.symrel
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,4-24,10); use=FStar.PCM.fst(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.PCM.symrel @u0 @x1) (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1))
    :pattern ((FStar.PCM.symrel @u0 @x1))
    :qid equation_FStar.PCM.symrel))
  :named equation_FStar.PCM.symrel))
; Equation for FStar.Real.one
;;; Fact-ids: Name FStar.Real.one; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(48,4-48,7); use=FStar.Real.fsti(48,4-48,7)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.Real.fsti(48,4-48,7); use=FStar.Real.fsti(48,4-48,7)
     (FStar.Real.one @u0)
     (BoxReal 1.0))
    :pattern
     (;; def=FStar.Real.fsti(48,4-48,7); use=FStar.Real.fsti(48,4-48,7)
      (FStar.Real.one @u0))
    :qid equation_FStar.Real.one))
  :named equation_FStar.Real.one))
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
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; Equation for Pulse.Lib.GhostPCMReference.ghost_pcm_ref
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.ghost_pcm_ref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(30,4-30,17); use=Pulse.Lib.GhostPCMReference.fsti(30,4-30,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.GhostPCMReference.ghost_pcm_ref @u0 @x1 @x2)
     Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref)
    :pattern ((Pulse.Lib.GhostPCMReference.ghost_pcm_ref @u0 @x1 @x2))
    :qid equation_Pulse.Lib.GhostPCMReference.ghost_pcm_ref))
  :named equation_Pulse.Lib.GhostPCMReference.ghost_pcm_ref))
; Equation for Pulse.Lib.GhostPCMReference.gref
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.gref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(40,4-40,8); use=Pulse.Lib.GhostPCMReference.fsti(40,4-40,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.GhostPCMReference.gref @u0 @x1 @x2)
     (Pulse.Lib.GhostPCMReference.ghost_pcm_ref @u0 @x1 @x2))
    :pattern ((Pulse.Lib.GhostPCMReference.gref @u0 @x1 @x2))
    :qid equation_Pulse.Lib.GhostPCMReference.gref))
  :named equation_Pulse.Lib.GhostPCMReference.gref))
; Equation for Pulse.Lib.GhostReference.pts_to
;;; Fact-ids: Name Pulse.Lib.GhostReference.pts_to; Namespace Pulse.Lib.GhostReference
(assert
 (! ;; def=Pulse.Lib.GhostReference.fst(29,4-29,10); use=Pulse.Lib.GhostReference.fst(29,4-29,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.GhostReference.pts_to @u0 @x1 @x2 @x3 @x4)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.GhostPCMReference.pts_to
       @u0
       (Pulse.Lib.PCM.Fraction.fractional @u0 @x1)
       (Pulse.Lib.PCM.Fraction.pcm_frac @u0 @x1)
       @x2
       (FStar.Pervasives.Native.Some
        @u0
        (FStar.Pervasives.Native.tuple2 @u0 U_zero @x1 PulseCore.FractionalPermission.perm)
        (FStar.Pervasives.Native.Mktuple2 @u0 U_zero @x1 PulseCore.FractionalPermission.perm @x4 @x3)))
      (Pulse.Lib.Core.pure (Pulse.Lib.PCM.Fraction.perm_ok @x3))))
    :pattern ((Pulse.Lib.GhostReference.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.GhostReference.pts_to))
  :named equation_Pulse.Lib.GhostReference.pts_to))
; Equation for Pulse.Lib.GhostReference.ref
;;; Fact-ids: Name Pulse.Lib.GhostReference.ref; Namespace Pulse.Lib.GhostReference
(assert
 (! ;; def=Pulse.Lib.GhostReference.fst(25,4-25,7); use=Pulse.Lib.GhostReference.fst(25,4-25,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.GhostReference.ref @u0 @x1)
     (Pulse.Lib.GhostPCMReference.ghost_pcm_ref
      @u0
      (Pulse.Lib.PCM.Fraction.fractional @u0 @x1)
      (Pulse.Lib.PCM.Fraction.pcm_frac @u0 @x1)))
    :pattern ((Pulse.Lib.GhostReference.ref @u0 @x1))
    :qid equation_Pulse.Lib.GhostReference.ref))
  :named equation_Pulse.Lib.GhostReference.ref))
; Equation for Pulse.Lib.PCM.Fraction.composable
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(25,4-25,14); use=Pulse.Lib.PCM.Fraction.fst(25,4-25,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.composable @u0 @x1)
     (Tm_abs_c0f00936dc2bba6ae112272ee018b263 @u0 @x1))
    :pattern ((Pulse.Lib.PCM.Fraction.composable @u0 @x1))
    :qid equation_Pulse.Lib.PCM.Fraction.composable))
  :named equation_Pulse.Lib.PCM.Fraction.composable))
; Equation for Pulse.Lib.PCM.Fraction.compose
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,4-31,11); use=Pulse.Lib.PCM.Fraction.fst(31,4-31,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3)
     (let
       ((@lb4
         (FStar.Pervasives.Native.Mktuple2
          @u0
          @u0
          (FStar.Pervasives.Native.option
           @u0
           (FStar.Pervasives.Native.tuple2 @u0 U_zero @x1 PulseCore.FractionalPermission.perm))
          (FStar.Pervasives.Native.option
           @u0
           (FStar.Pervasives.Native.tuple2 @u0 U_zero @x1 PulseCore.FractionalPermission.perm))
          @x2
          @x3)))
      (ite
       (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
       (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)
       (ite
        (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))
        (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)
        (ite
         (and
          (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
          (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
         (FStar.Pervasives.Native.Some
          @u0
          (FStar.Pervasives.Native.tuple2 @u0 U_zero @x1 PulseCore.FractionalPermission.perm)
          (FStar.Pervasives.Native.Mktuple2
           @u0
           U_zero
           @x1
           PulseCore.FractionalPermission.perm
           (FStar.Pervasives.Native.Mktuple2_@_1
            (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
           (FStar.Real.op_Plus_Dot
            (FStar.Pervasives.Native.Mktuple2_@_2
             (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
            (FStar.Pervasives.Native.Mktuple2_@_2
             (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))))
         Tm_unit)))))
    :pattern ((Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.PCM.Fraction.compose))
  :named equation_Pulse.Lib.PCM.Fraction.compose))
; Equation for Pulse.Lib.PCM.Fraction.fractional
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.fractional; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(24,4-24,14); use=Pulse.Lib.PCM.Fraction.fst(24,4-24,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.fractional @u0 @x1)
     (FStar.Pervasives.Native.option
      @u0
      (FStar.Pervasives.Native.tuple2 @u0 U_zero @x1 PulseCore.FractionalPermission.perm)))
    :pattern ((Pulse.Lib.PCM.Fraction.fractional @u0 @x1))
    :qid equation_Pulse.Lib.PCM.Fraction.fractional))
  :named equation_Pulse.Lib.PCM.Fraction.fractional))
; Equation for Pulse.Lib.PCM.Fraction.pcm_frac
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(37,4-37,12); use=Pulse.Lib.PCM.Fraction.fst(37,4-37,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.PCM.Fraction.pcm_frac @u0 @x1)
     (FStar.PCM.Mkpcm
      @u0
      (Pulse.Lib.PCM.Fraction.fractional @u0 @x1)
      (FStar.PCM.Mkpcm_
       @u0
       (Pulse.Lib.PCM.Fraction.fractional @u0 @x1)
       (Pulse.Lib.PCM.Fraction.composable @u0 @x1)
       (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok @u0) @x1)
       (FStar.Pervasives.Native.None
        @u0
        (FStar.Pervasives.Native.tuple2 @u0 U_zero @x1 PulseCore.FractionalPermission.perm)))
      (Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 @u0 @x1)
      (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u0 @x1)
      (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u0 @x1)
      (Tm_abs_4d3ba44f7e19b27b2f5e7c5830328277 @u0 @x1)
      (Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac @u0 @x1)))
    :pattern ((Pulse.Lib.PCM.Fraction.pcm_frac @u0 @x1))
    :qid equation_Pulse.Lib.PCM.Fraction.pcm_frac))
  :named equation_Pulse.Lib.PCM.Fraction.pcm_frac))
; Equation for Pulse.Lib.PCM.Fraction.perm_ok
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.perm_ok; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(63,4-63,11); use=Pulse.Lib.PCM.Fraction.fst(63,4-63,11)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.PCM.Fraction.perm_ok @x0) (FStar.Real.op_Less_Equals_Dot @x0 (BoxReal 1.0)))
    :pattern ((Pulse.Lib.PCM.Fraction.perm_ok @x0))
    :qid equation_Pulse.Lib.PCM.Fraction.perm_ok))
  :named equation_Pulse.Lib.PCM.Fraction.perm_ok))
; Equation for PulseCore.FractionalPermission.perm
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (= PulseCore.FractionalPermission.perm Tm_refine_588475a4f32aab63f8300c00cddd4868)
  :named equation_PulseCore.FractionalPermission.perm))
; fresh token
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe))
   (! (= 159 (Term_constr_id (FStar.PCM.pcm@tok @u0)))
    :pattern ((FStar.PCM.pcm@tok @u0))
    :qid fresh_token_FStar.PCM.pcm@tok))
  :named fresh_token_FStar.PCM.pcm@tok))
; fresh token
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe))
   (! (= 107 (Term_constr_id (FStar.PCM.pcm_@tok @u0)))
    :pattern ((FStar.PCM.pcm_@tok @u0))
    :qid fresh_token_FStar.PCM.pcm_@tok))
  :named fresh_token_FStar.PCM.pcm_@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Pervasives.Native.option@tok @u0)))
    :pattern ((FStar.Pervasives.Native.option@tok @u0))
    :qid fresh_token_FStar.Pervasives.Native.option@tok))
  :named fresh_token_FStar.Pervasives.Native.option@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
; inversion axiom
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.PCM.pcm @u2 @x3))
     (and (is-FStar.PCM.Mkpcm @x1) (= @u2 (FStar.PCM.Mkpcm_@0 @x1)) (= @x3 (FStar.PCM.Mkpcm_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.PCM.pcm @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.PCM.pcm))
  :named fuel_guarded_inversion_FStar.PCM.pcm))
; inversion axiom
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.PCM.pcm_ @u2 @x3))
     (and
      (is-FStar.PCM.Mkpcm_ @x1)
      (= @u2 (FStar.PCM.Mkpcm__@0 @x1))
      (= @x3 (FStar.PCM.Mkpcm__@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.PCM.pcm_ @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.PCM.pcm_))
  :named fuel_guarded_inversion_FStar.PCM.pcm_))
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
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0)
     (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm___item__composable))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm___item__composable))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm___item__op@tok @u0)
     (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm___item__op))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm___item__op))
; function token typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named function_token_typing_FStar.Real.real))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_Pulse.Lib.Core.slprop))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless_emp; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Pulse.Lib.Core.timeless_emp
   (Prims.squash (Pulse.Lib.Core.timeless (Pulse.Lib.Core.emp Dummy_value))))
  :named function_token_typing_Pulse.Lib.Core.timeless_emp))
; function token typing
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! (HasType Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref))
; function token typing
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(25,4-25,14); use=Pulse.Lib.PCM.Fraction.fst(25,4-25,14)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.PCM.Fraction.composable@tok @u0)
     (Tm_arrow_31405862dd3da9cd5a37802606b83bf1 @u0))
    :pattern ((Pulse.Lib.PCM.Fraction.composable@tok @u0))
    :qid function_token_typing_Pulse.Lib.PCM.Fraction.composable))
  :named function_token_typing_Pulse.Lib.PCM.Fraction.composable))
; function token typing
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,4-31,11); use=Pulse.Lib.PCM.Fraction.fst(31,4-31,11)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.PCM.Fraction.compose@tok @u0)
     (Tm_arrow_68eb49983b98293f29fd2345005573ce @u0))
    :pattern ((Pulse.Lib.PCM.Fraction.compose@tok @u0))
    :qid function_token_typing_Pulse.Lib.PCM.Fraction.compose))
  :named function_token_typing_Pulse.Lib.PCM.Fraction.compose))
; function token typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named function_token_typing_PulseCore.FractionalPermission.perm))
; haseq for Tm_refine_008234c63858379db49cc5ea2545247b
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(56,2-59,46); use=FStar.PCM.fst(56,2-59,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_008234c63858379db49cc5ea2545247b))
  :named haseqTm_refine_008234c63858379db49cc5ea2545247b))
; haseq for Tm_refine_0c9cc7066f159da9f2304f36bc009670
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x3)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named haseqTm_refine_0c9cc7066f159da9f2304f36bc009670))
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
; haseq for Tm_refine_588475a4f32aab63f8300c00cddd4868
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_588475a4f32aab63f8300c00cddd4868))
   (Valid (Prims.hasEq U_zero FStar.Real.real)))
  :named haseqTm_refine_588475a4f32aab63f8300c00cddd4868))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_a423178f66df7d3425e096326839d148
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,33-31,68); use=Pulse.Lib.PCM.Fraction.fst(31,33-31,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_a423178f66df7d3425e096326839d148 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_a423178f66df7d3425e096326839d148 @u0 @x1 @x2))))
    :qid haseqTm_refine_a423178f66df7d3425e096326839d148))
  :named haseqTm_refine_a423178f66df7d3425e096326839d148))
; haseq for Tm_refine_b12092c65c1c48799fb8f0642b431935
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(64,2-65,27); use=FStar.PCM.fst(64,2-65,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b12092c65c1c48799fb8f0642b431935))
  :named haseqTm_refine_b12092c65c1c48799fb8f0642b431935))
; haseq for Tm_refine_b36aec17ab518ffeb2440b8fbbd36093
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.PCM.fst(54,2-55,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_b36aec17ab518ffeb2440b8fbbd36093))
  :named haseqTm_refine_b36aec17ab518ffeb2440b8fbbd36093))
; haseq for Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
  :named haseqTm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
; haseq for Tm_refine_b8db5a672f5081a8d8af76d8f5919128
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(38,4-38,32); use=FStar.PCM.fst(38,4-38,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_b8db5a672f5081a8d8af76d8f5919128))
  :named haseqTm_refine_b8db5a672f5081a8d8af76d8f5919128))
; haseq for Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,27-24,80); use=FStar.PCM.fst(24,27-24,80)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1))))
    :qid haseqTm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
  :named haseqTm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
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
; haseq for Tm_refine_e999f29571cb29862018b18f47c1eeaf
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.PCM.fst(44,2-44,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e999f29571cb29862018b18f47c1eeaf))
  :named haseqTm_refine_e999f29571cb29862018b18f47c1eeaf))
; haseq for Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(45,2-47,48); use=FStar.PCM.fst(45,2-47,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
  :named haseqTm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
; interpretation_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(45,26-45,28); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u3 @x4) @x0) @x1) @x2)
     Tm_unit)
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u3 @x4) @x0) @x1) @x2))
    :qid interpretation_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c))
  :named interpretation_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c))
; interpretation_Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(47,21-47,25); use=Pulse.Lib.PCM.Fraction.fst(47,21-47,25)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (= (ApplyTT (Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac @u1 @x2) @x0) Prims.l_True)
    :pattern ((ApplyTT (Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac @u1 @x2) @x0))
    :qid interpretation_Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac))
  :named interpretation_Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac))
; interpretation_Tm_abs_4d3ba44f7e19b27b2f5e7c5830328277
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(46,22-46,24); use=Pulse.Lib.PCM.Fraction.fst(46,22-46,24)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (= (ApplyTT (Tm_abs_4d3ba44f7e19b27b2f5e7c5830328277 @u1 @x2) @x0) Tm_unit)
    :pattern ((ApplyTT (Tm_abs_4d3ba44f7e19b27b2f5e7c5830328277 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_4d3ba44f7e19b27b2f5e7c5830328277))
  :named interpretation_Tm_abs_4d3ba44f7e19b27b2f5e7c5830328277))
; interpretation_Tm_abs_c0f00936dc2bba6ae112272ee018b263
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(27,4-30,64); use=Pulse.Lib.PCM.Fraction.fst(27,4-30,64)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_c0f00936dc2bba6ae112272ee018b263 @u2 @x3) @x0) @x1)
     (let
       ((@lb4
         (FStar.Pervasives.Native.Mktuple2
          @u2
          @u2
          (FStar.Pervasives.Native.option
           @u2
           (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm))
          (FStar.Pervasives.Native.option
           @u2
           (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm))
          @x0
          @x1)))
      (ite
       (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
       Prims.l_True
       (ite
        (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))
        Prims.l_True
        (ite
         (and
          (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
          (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
         (Prims.l_and
          (Prims.eq2
           @u2
           @x3
           (FStar.Pervasives.Native.Mktuple2_@_1
            (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
           (FStar.Pervasives.Native.Mktuple2_@_1
            (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
          (FStar.Real.op_Less_Equals_Dot
           (FStar.Real.op_Plus_Dot
            (FStar.Pervasives.Native.Mktuple2_@_2
             (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
            (FStar.Pervasives.Native.Mktuple2_@_2
             (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
           (FStar.Real.one Dummy_value)))
         Tm_unit)))))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_c0f00936dc2bba6ae112272ee018b263 @u2 @x3) @x0) @x1))
    :qid interpretation_Tm_abs_c0f00936dc2bba6ae112272ee018b263))
  :named interpretation_Tm_abs_c0f00936dc2bba6ae112272ee018b263))
; interpretation_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(43,21-43,23); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (= (ApplyTT (ApplyTT (Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 @u2 @x3) @x0) @x1) Tm_unit)
    :pattern ((ApplyTT (ApplyTT (Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 @u2 @x3) @x0) @x1))
    :qid interpretation_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8))
  :named interpretation_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8))
; interpretation_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(44,24-44,26); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u3 @x4) @x0) @x1) @x2)
     Tm_unit)
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u3 @x4) @x0) @x1) @x2))
    :qid interpretation_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35))
  :named interpretation_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35))
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! (and
   ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.PCM.pcm@tok @u0))
     :pattern ((FStar.PCM.pcm@tok @u0))
     :qid kinding_FStar.PCM.pcm@tok))
   ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.pcm @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.PCM.pcm @u0 @x1))
     :qid kinding_FStar.PCM.pcm@tok.1)))
  :named kinding_FStar.PCM.pcm@tok))
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! (and
   ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.PCM.pcm_@tok @u0))
     :pattern ((FStar.PCM.pcm_@tok @u0))
     :qid kinding_FStar.PCM.pcm_@tok))
   ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.pcm_ @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.PCM.pcm_ @u0 @x1))
     :qid kinding_FStar.PCM.pcm_@tok.1)))
  :named kinding_FStar.PCM.pcm_@tok))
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
; kinding_Tm_arrow_261547a6f0b679477df69b0d911435bb
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(25,27-25,41); use=Pulse.Lib.PCM.Fraction.fst(38,2-47,26)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_261547a6f0b679477df69b0d911435bb @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_261547a6f0b679477df69b0d911435bb @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_261547a6f0b679477df69b0d911435bb))
  :named kinding_Tm_arrow_261547a6f0b679477df69b0d911435bb))
; kinding_Tm_arrow_31405862dd3da9cd5a37802606b83bf1
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-25,41); use=Pulse.Lib.PCM.Fraction.fst(25,16-25,41)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_31405862dd3da9cd5a37802606b83bf1 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_31405862dd3da9cd5a37802606b83bf1 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_31405862dd3da9cd5a37802606b83bf1))
  :named kinding_Tm_arrow_31405862dd3da9cd5a37802606b83bf1))
; kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
  :named kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
; kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,18-65,27); use=FStar.PCM.fst(63,4-65,27)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
  :named kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
; kinding_Tm_arrow_68eb49983b98293f29fd2345005573ce
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(24,18-31,83); use=Pulse.Lib.PCM.Fraction.fst(31,13-31,83)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_68eb49983b98293f29fd2345005573ce @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_68eb49983b98293f29fd2345005573ce @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_68eb49983b98293f29fd2345005573ce))
  :named kinding_Tm_arrow_68eb49983b98293f29fd2345005573ce))
; kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
  :named kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
; kinding_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(26,13-26,25); use=Pulse.Lib.PCM.Fraction.fst(26,13-26,25)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_c6088ecbaed1a835a4e997b6fa556488 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_c6088ecbaed1a835a4e997b6fa556488 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488))
  :named kinding_Tm_arrow_c6088ecbaed1a835a4e997b6fa556488))
; kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275))
  :named kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275))
; kinding_Tm_arrow_da5936f5874c2d80cb185c7556127efb
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
  :named kinding_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
; kinding_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
  :named kinding_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
; kinding_Tm_arrow_e14da214a54226494910be7e049c0cf9
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e14da214a54226494910be7e049c0cf9))
  :named kinding_Tm_arrow_e14da214a54226494910be7e049c0cf9))
; kinding_Tm_arrow_e1534e83cb62e69f328ebb02235e963c
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
  :named kinding_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,12-24,44); use=FStar.PCM.fst(24,30-24,44)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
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
; Lemma: Pulse.Lib.Core.timeless_pure
;;; Fact-ids: Name Pulse.Lib.Core.timeless_pure; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.prop)
     ;; def=Pulse.Lib.Core.fsti(84,8-84,27); use=Pulse.Lib.Core.fsti(84,8-84,27)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(84,8-84,27); use=Pulse.Lib.Core.fsti(84,8-84,27)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.pure @x0))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.pure @x0)))
    :qid lemma_Pulse.Lib.Core.timeless_pure))
  :named lemma_Pulse.Lib.Core.timeless_pure))
; Lemma: Pulse.Lib.Core.timeless_star
;;; Fact-ids: Name Pulse.Lib.Core.timeless_star; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Core.slprop)
      (HasType @x1 Pulse.Lib.Core.slprop)
      ;; def=Pulse.Lib.Core.fsti(91,14-91,24); use=Pulse.Lib.Core.fsti(91,14-91,24)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(91,14-91,24); use=Pulse.Lib.Core.fsti(91,14-91,24)
       (Pulse.Lib.Core.timeless @x0))
      ;; def=Pulse.Lib.Core.fsti(91,28-91,38); use=Pulse.Lib.Core.fsti(91,28-91,38)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(91,28-91,38); use=Pulse.Lib.Core.fsti(91,28-91,38)
       (Pulse.Lib.Core.timeless @x1)))
     ;; def=Pulse.Lib.Core.fsti(92,13-92,30); use=Pulse.Lib.Core.fsti(92,13-92,30)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(92,13-92,30); use=Pulse.Lib.Core.fsti(92,13-92,30)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_Star_Star @x0 @x1))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_Star_Star @x0 @x1)))
    :qid lemma_Pulse.Lib.Core.timeless_star))
  :named lemma_Pulse.Lib.Core.timeless_star))
; Lemma: Pulse.Lib.GhostPCMReference.pts_to_is_timeless
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.pts_to_is_timeless; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 (Pulse.Lib.GhostPCMReference.gref @u0 @x1 @x2))
      (HasType @x4 @x1))
     ;; def=Pulse.Lib.GhostPCMReference.fsti(63,8-63,31); use=Pulse.Lib.GhostPCMReference.fsti(63,8-63,31)
     (Valid
      ;; def=Pulse.Lib.GhostPCMReference.fsti(63,8-63,31); use=Pulse.Lib.GhostPCMReference.fsti(63,8-63,31)
      (Pulse.Lib.Core.timeless (Pulse.Lib.GhostPCMReference.pts_to @u0 @x1 @x2 @x3 @x4))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.GhostPCMReference.pts_to @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_Pulse.Lib.GhostPCMReference.pts_to_is_timeless))
  :named lemma_Pulse.Lib.GhostPCMReference.pts_to_is_timeless))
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
;;; Fact-ids: Name Pulse.Lib.Core.hide_div; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(320,30-320,61); use=Pulse.Lib.Core.fsti(320,30-320,61)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Core.fsti(320,30-320,61); use=Pulse.Lib.Core.fsti(320,30-320,61)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (HasType @x2 Pulse.Lib.Core.slprop)
        (HasType @x3 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0)))
       (HasType
        (Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da @x1 @x2 @x3)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da @x1 @x2 @x3)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da))
  :named non_total_function_typing_Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da))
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
;;; Fact-ids: Name FStar.Real.op_Greater_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(41,7-41,8); use=FStar.Real.fsti(41,7-41,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Valid (FStar.Real.op_Greater_Dot @x0 @x1)) (> (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))
    :pattern ((FStar.Real.op_Greater_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Greater_Dot))
  :named primitive_FStar.Real.op_Greater_Dot))
;;; Fact-ids: Name FStar.Real.op_Less_Equals_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(45,6-45,9); use=FStar.Real.fsti(45,6-45,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Valid (FStar.Real.op_Less_Equals_Dot @x0 @x1))
     (<= (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))
    :pattern ((FStar.Real.op_Less_Equals_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Less_Equals_Dot))
  :named primitive_FStar.Real.op_Less_Equals_Dot))
;;; Fact-ids: Name FStar.Real.op_Plus_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(36,6-36,8); use=FStar.Real.fsti(36,6-36,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Real.op_Plus_Dot @x0 @x1) (BoxReal (+ (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1))))
    :pattern ((FStar.Real.op_Plus_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Plus_Dot))
  :named primitive_FStar.Real.op_Plus_Dot))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2) (FStar.PCM.Mkpcm__@composable @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm__@composable))
  :named proj_equation_FStar.PCM.Mkpcm__@composable))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__one; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(31,2-31,5); use=FStar.PCM.fst(31,2-31,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2) (FStar.PCM.Mkpcm__@one @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm__@one))
  :named proj_equation_FStar.PCM.Mkpcm__@one))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2) (FStar.PCM.Mkpcm__@op @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm__@op))
  :named proj_equation_FStar.PCM.Mkpcm__@op))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@0 (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @u0)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@0))
  :named projection_inverse_FStar.PCM.Mkpcm_@0))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@a (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x1)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@a))
  :named projection_inverse_FStar.PCM.Mkpcm_@a))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@assoc (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x4)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@assoc))
  :named projection_inverse_FStar.PCM.Mkpcm_@assoc))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@assoc_r (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x5)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@assoc_r))
  :named projection_inverse_FStar.PCM.Mkpcm_@assoc_r))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@comm (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x3)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@comm))
  :named projection_inverse_FStar.PCM.Mkpcm_@comm))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@is_unit (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x6)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@is_unit))
  :named projection_inverse_FStar.PCM.Mkpcm_@is_unit))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@p (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x2)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@p))
  :named projection_inverse_FStar.PCM.Mkpcm_@p))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@refine (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x7)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@refine))
  :named projection_inverse_FStar.PCM.Mkpcm_@refine))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@0 (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@0))
  :named projection_inverse_FStar.PCM.Mkpcm__@0))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@a (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x1)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@a))
  :named projection_inverse_FStar.PCM.Mkpcm__@a))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@composable (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@composable))
  :named projection_inverse_FStar.PCM.Mkpcm__@composable))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@one (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@one))
  :named projection_inverse_FStar.PCM.Mkpcm__@one))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@op (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@op))
  :named projection_inverse_FStar.PCM.Mkpcm__@op))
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
; real inversion
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 FStar.Real.real) (is-BoxReal @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Real.real))
    :qid real_inversion))
  :named real_inversion))
; real typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (forall ((@u0 Real))
   (! (HasType (BoxReal @u0) FStar.Real.real) :pattern ((BoxReal @u0)) :qid real_typing))
  :named real_typing))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(56,2-59,46); use=FStar.PCM.fst(56,2-59,46)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_008234c63858379db49cc5ea2545247b @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(56,2-59,46)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(56,2-56,7)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.PCM.fst(57,7-57,23); use=FStar.PCM.fst(56,2-56,7)
           (Valid
            ;; def=FStar.PCM.fst(57,7-57,23); use=FStar.PCM.fst(56,2-56,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x5)
             @x6))
           ;; def=FStar.PCM.fst(58,7-58,32); use=FStar.PCM.fst(56,2-56,7)
           (Valid
            ;; def=FStar.PCM.fst(58,7-58,32); use=FStar.PCM.fst(56,2-56,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x7)
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
              @x6)))
           ;; def=FStar.PCM.fst(59,7-59,45); use=FStar.PCM.fst(56,2-56,7)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x7)
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
              @x6))
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4)
              (ApplyTT
               (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x7)
               @x5))
             @x6)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(56,2-59,46)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(56,2-59,46)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_008234c63858379db49cc5ea2545247b.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_008234c63858379db49cc5ea2545247b @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_008234c63858379db49cc5ea2545247b))
  :named refinement_interpretation_Tm_refine_008234c63858379db49cc5ea2545247b))
; refinement_interpretation
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x5)
      ;; def=FStar.Ghost.fsti(133,27-133,34); use=FStar.Ghost.fsti(133,27-133,34)
      (Valid
       ;; def=FStar.Ghost.fsti(133,27-133,34); use=FStar.Ghost.fsti(133,27-133,34)
       (ApplyTT (ApplyTT @x3 @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named refinement_interpretation_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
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
; refinement_interpretation
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! ;; def=PulseCore.FractionalPermission.fst(34,20-34,40); use=PulseCore.FractionalPermission.fst(34,20-34,40)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_588475a4f32aab63f8300c00cddd4868)
     (and
      (HasTypeFuel @u0 @x1 FStar.Real.real)
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (Valid
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_588475a4f32aab63f8300c00cddd4868))
    :qid refinement_interpretation_Tm_refine_588475a4f32aab63f8300c00cddd4868))
  :named refinement_interpretation_Tm_refine_588475a4f32aab63f8300c00cddd4868))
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
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,33-31,68); use=Pulse.Lib.PCM.Fraction.fst(31,33-31,68)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a423178f66df7d3425e096326839d148 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
      ;; def=Pulse.Lib.PCM.Fraction.fst(31,50-31,66); use=Pulse.Lib.PCM.Fraction.fst(31,50-31,66)
      (Valid
       ;; def=Pulse.Lib.PCM.Fraction.fst(31,50-31,66); use=Pulse.Lib.PCM.Fraction.fst(31,50-31,66)
       (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Fraction.composable@tok @u2) @x3) @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a423178f66df7d3425e096326839d148 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a423178f66df7d3425e096326839d148))
  :named refinement_interpretation_Tm_refine_a423178f66df7d3425e096326839d148))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(64,2-65,27); use=FStar.PCM.fst(64,2-65,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(64,2-65,27)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(64,2-64,7)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.unit)
           ;; def=FStar.PCM.fst(64,9-64,29); use=FStar.PCM.fst(64,2-64,7)
           (Valid
            ;; def=FStar.PCM.fst(64,9-64,29); use=FStar.PCM.fst(64,2-64,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x5)
             (FStar.PCM.__proj__Mkpcm___item__one @u2 @x3 @x4)))
           ;; def=FStar.PCM.fst(65,9-65,26); use=FStar.PCM.fst(64,2-64,7)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
             (FStar.PCM.__proj__Mkpcm___item__one @u2 @x3 @x4))
            @x5))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(64,2-65,27)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(64,2-65,27)
           (= @x6 @x1)))
         :qid refinement_interpretation_Tm_refine_b12092c65c1c48799fb8f0642b431935.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b12092c65c1c48799fb8f0642b431935))
  :named refinement_interpretation_Tm_refine_b12092c65c1c48799fb8f0642b431935))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.PCM.fst(54,2-55,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.PCM.fst(54,7-54,23)
      (Valid
       ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.PCM.fst(54,7-54,23)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x5)
        @x6))
      ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.PCM.fst(55,7-55,32)
      (Valid
       ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.PCM.fst(55,7-55,32)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
          @x6))
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
  :named refinement_interpretation_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.PCM.fst(30,17-30,31)
      (Valid
       ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.PCM.fst(30,17-30,31)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
  :named refinement_interpretation_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(38,4-38,32); use=FStar.PCM.fst(38,4-38,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(38,4-38,32)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(38,4-38,9)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.unit)
           ;; def=FStar.PCM.fst(38,10-38,32); use=FStar.PCM.fst(38,4-38,9)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
             @x6)
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x6)
             @x5)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(38,4-38,32)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(38,4-38,32)
           (= @x7 @x1)))
         :qid refinement_interpretation_Tm_refine_b8db5a672f5081a8d8af76d8f5919128.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
  :named refinement_interpretation_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,27-24,80); use=FStar.PCM.fst(24,27-24,80)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x3 @u2))
      ;; def=FStar.PCM.fst(24,48-24,78); use=FStar.PCM.fst(24,48-24,78)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x3) (HasType @x5 @x3))
         ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.PCM.fst(24,61-24,77)
         (iff
          ;; def=FStar.PCM.fst(24,61-24,66); use=FStar.PCM.fst(24,61-24,66)
          (Valid
           ;; def=FStar.PCM.fst(24,61-24,66); use=FStar.PCM.fst(24,61-24,66)
           (ApplyTT (ApplyTT @x1 @x4) @x5))
          ;; def=FStar.PCM.fst(24,72-24,77); use=FStar.PCM.fst(24,72-24,77)
          (Valid
           ;; def=FStar.PCM.fst(24,72-24,77); use=FStar.PCM.fst(24,72-24,77)
           (ApplyTT (ApplyTT @x1 @x5) @x4))))
        :qid refinement_interpretation_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
  :named refinement_interpretation_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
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
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.PCM.fst(44,2-44,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.PCM.fst(44,6-44,22)
      (Valid
       ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.PCM.fst(44,6-44,22)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x5)
        @x1))
      ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.PCM.fst(44,26-44,51)
      (Valid
       ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.PCM.fst(44,26-44,51)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x6)
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
         @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
  :named refinement_interpretation_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(45,2-47,48); use=FStar.PCM.fst(45,2-47,48)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(45,2-47,48)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(45,2-45,7)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.PCM.fst(45,9-45,25); use=FStar.PCM.fst(45,2-45,7)
           (Valid
            ;; def=FStar.PCM.fst(45,9-45,25); use=FStar.PCM.fst(45,2-45,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x5)
             @x6))
           ;; def=FStar.PCM.fst(46,9-46,34); use=FStar.PCM.fst(45,2-45,7)
           (Valid
            ;; def=FStar.PCM.fst(46,9-46,34); use=FStar.PCM.fst(45,2-45,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              (ApplyTT
               (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
               @x6))
             @x7))
           ;; def=FStar.PCM.fst(47,9-47,47); use=FStar.PCM.fst(45,2-45,7)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x6)
              @x7))
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4)
              (ApplyTT
               (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
               @x6))
             @x7)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(45,2-47,48)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(45,2-47,48)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
  :named refinement_interpretation_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(56,2-59,46); use=FStar.PCM.fst(56,2-59,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_008234c63858379db49cc5ea2545247b))
  :named refinement_kinding_Tm_refine_008234c63858379db49cc5ea2545247b))
; refinement kinding
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
; refinement kinding
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
; refinement kinding
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType Tm_refine_588475a4f32aab63f8300c00cddd4868 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_588475a4f32aab63f8300c00cddd4868))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,33-31,68); use=Pulse.Lib.PCM.Fraction.fst(31,33-31,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a423178f66df7d3425e096326839d148 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_a423178f66df7d3425e096326839d148 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_a423178f66df7d3425e096326839d148))
  :named refinement_kinding_Tm_refine_a423178f66df7d3425e096326839d148))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(64,2-65,27); use=FStar.PCM.fst(64,2-65,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b12092c65c1c48799fb8f0642b431935))
  :named refinement_kinding_Tm_refine_b12092c65c1c48799fb8f0642b431935))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.PCM.fst(54,2-55,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
  :named refinement_kinding_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
  :named refinement_kinding_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(38,4-38,32); use=FStar.PCM.fst(38,4-38,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
  :named refinement_kinding_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,27-24,80); use=FStar.PCM.fst(24,27-24,80)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
  :named refinement_kinding_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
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
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.PCM.fst(44,2-44,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
  :named refinement_kinding_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(45,2-47,48); use=FStar.PCM.fst(45,2-47,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
  :named refinement_kinding_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
; subterm ordering
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.PCM.pcm @u1 @x9))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (FStar.PCM.pcm @u1 @x9)))
    :qid subterm_ordering_FStar.PCM.Mkpcm))
  :named subterm_ordering_FStar.PCM.Mkpcm))
; subterm ordering
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6)))
    :qid subterm_ordering_FStar.PCM.Mkpcm_))
  :named subterm_ordering_FStar.PCM.Mkpcm_))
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
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__composable.1))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__composable))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm___item__composable))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__op.1))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__op))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm___item__op))
; name-token correspondence
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.PCM.pcm@tok @u0) @x1) (FStar.PCM.pcm @u0 @x1))
    :pattern ((ApplyTT (FStar.PCM.pcm@tok @u0) @x1))
    :pattern ((FStar.PCM.pcm @u0 @x1))
    :qid token_correspondence_FStar.PCM.pcm@tok))
  :named token_correspondence_FStar.PCM.pcm@tok))
; name-token correspondence
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.PCM.pcm_@tok @u0) @x1) (FStar.PCM.pcm_ @u0 @x1))
    :pattern ((ApplyTT (FStar.PCM.pcm_@tok @u0) @x1))
    :pattern ((FStar.PCM.pcm_ @u0 @x1))
    :qid token_correspondence_FStar.PCM.pcm_@tok))
  :named token_correspondence_FStar.PCM.pcm_@tok))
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
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(25,4-25,14); use=Pulse.Lib.PCM.Fraction.fst(25,4-25,14)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.PCM.Fraction.fst(25,4-25,14); use=Pulse.Lib.PCM.Fraction.fst(25,4-25,14)
    (forall ((@x1 Term))
     (! (=
       (ApplyTT (Pulse.Lib.PCM.Fraction.composable@tok @u0) @x1)
       (Pulse.Lib.PCM.Fraction.composable @u0 @x1))
      :pattern ((ApplyTT (Pulse.Lib.PCM.Fraction.composable@tok @u0) @x1))
      :pattern ((Pulse.Lib.PCM.Fraction.composable @u0 @x1))
      :qid token_correspondence_Pulse.Lib.PCM.Fraction.composable.1))
    :pattern ((Pulse.Lib.PCM.Fraction.composable@tok @u0))
    :qid token_correspondence_Pulse.Lib.PCM.Fraction.composable))
  :named token_correspondence_Pulse.Lib.PCM.Fraction.composable))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,4-31,11); use=Pulse.Lib.PCM.Fraction.fst(31,4-31,11)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,4-31,11); use=Pulse.Lib.PCM.Fraction.fst(31,4-31,11)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok @u0) @x1) @x2) @x3)
       (Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Fraction.compose@tok @u0) @x1) @x2) @x3))
      :pattern ((Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3))
      :qid token_correspondence_Pulse.Lib.PCM.Fraction.compose.1))
    :pattern ((Pulse.Lib.PCM.Fraction.compose@tok @u0))
    :qid token_correspondence_Pulse.Lib.PCM.Fraction.compose))
  :named token_correspondence_Pulse.Lib.PCM.Fraction.compose))
; tot_fun_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(45,26-45,28); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
  (forall ((@u0 Universe) (@x1 Term))
   (! (and
     (IsTotFun (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u0 @x1))
     ;; def=Pulse.Lib.PCM.Fraction.fst(45,26-45,28); use=Pulse.Lib.PCM.Fraction.fst(45,26-45,28)
     (forall ((@x2 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u0 @x1) @x2))
       :pattern ((ApplyTT (Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u0 @x1) @x2))
       :qid tot_fun_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c.1)))
    :pattern ((Tm_abs_07d5acbc985147da0cee56f1b0e3f91c @u0 @x1))
    :qid tot_fun_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c))
  :named tot_fun_Tm_abs_07d5acbc985147da0cee56f1b0e3f91c))
; tot_fun_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(43,21-43,23); use=Pulse.Lib.PCM.Fraction.fst(43,21-43,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (IsTotFun (Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 @u0 @x1))
    :pattern ((Tm_abs_d7ef82c8e151d857266f00dd87dad2a8 @u0 @x1))
    :qid tot_fun_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8))
  :named tot_fun_Tm_abs_d7ef82c8e151d857266f00dd87dad2a8))
; tot_fun_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(44,24-44,26); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
  (forall ((@u0 Universe) (@x1 Term))
   (! (and
     (IsTotFun (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u0 @x1))
     ;; def=Pulse.Lib.PCM.Fraction.fst(44,24-44,26); use=Pulse.Lib.PCM.Fraction.fst(44,24-44,26)
     (forall ((@x2 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u0 @x1) @x2))
       :pattern ((ApplyTT (Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u0 @x1) @x2))
       :qid tot_fun_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35.1)))
    :pattern ((Tm_abs_f9d9484219fbbf61d69b4151e29c9b35 @u0 @x1))
    :qid tot_fun_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35))
  :named tot_fun_Tm_abs_f9d9484219fbbf61d69b4151e29c9b35))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2) (FStar.PCM.symrel @u0 @x1)))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm___item__composable))
  :named typing_FStar.PCM.__proj__Mkpcm___item__composable))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__one; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(31,2-31,5); use=FStar.PCM.fst(31,2-31,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2) @x1))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm___item__one))
  :named typing_FStar.PCM.__proj__Mkpcm___item__one))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType
      (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
      (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x1 @u0 @x2)))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm___item__op))
  :named typing_FStar.PCM.__proj__Mkpcm___item__op))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,4-41,15); use=FStar.PCM.fst(41,4-41,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_assoc_l @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_assoc_l @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_assoc_l))
  :named typing_FStar.PCM.lem_assoc_l))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,4-51,15); use=FStar.PCM.fst(51,4-51,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_assoc_r @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_assoc_r @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_assoc_r))
  :named typing_FStar.PCM.lem_assoc_r))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,4-35,19); use=FStar.PCM.fst(35,4-35,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_commutative @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_commutative @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_commutative))
  :named typing_FStar.PCM.lem_commutative))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,4-62,15); use=FStar.PCM.fst(62,4-62,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_is_unit @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_is_unit @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_is_unit))
  :named typing_FStar.PCM.lem_is_unit))
; free var typing
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,4-24,10); use=FStar.PCM.fst(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.symrel @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.PCM.symrel @u0 @x1))
    :qid typing_FStar.PCM.symrel))
  :named typing_FStar.PCM.symrel))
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
;;; Fact-ids: Name FStar.Real.one; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(48,4-48,7); use=FStar.Real.fsti(48,4-48,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Real.one @u0) FStar.Real.real)
    :pattern ((FStar.Real.one @u0))
    :qid typing_FStar.Real.one))
  :named typing_FStar.Real.one))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Greater_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(41,7-41,8); use=FStar.Real.fsti(41,7-41,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Greater_Dot @x0 @x1) Prims.prop))
    :pattern ((FStar.Real.op_Greater_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Greater_Dot))
  :named typing_FStar.Real.op_Greater_Dot))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Less_Equals_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(45,6-45,9); use=FStar.Real.fsti(45,6-45,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Less_Equals_Dot @x0 @x1) Prims.prop))
    :pattern ((FStar.Real.op_Less_Equals_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Less_Equals_Dot))
  :named typing_FStar.Real.op_Less_Equals_Dot))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Plus_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(36,6-36,8); use=FStar.Real.fsti(36,6-36,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Plus_Dot @x0 @x1) FStar.Real.real))
    :pattern ((FStar.Real.op_Plus_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Plus_Dot))
  :named typing_FStar.Real.op_Plus_Dot))
; free var typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named typing_FStar.Real.real))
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
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.emp; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(77,4-77,7); use=Pulse.Lib.Core.fsti(77,4-77,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.Core.emp @u0) Pulse.Lib.Core.slprop)
    :pattern ((Pulse.Lib.Core.emp @u0))
    :qid typing_Pulse.Lib.Core.emp))
  :named typing_Pulse.Lib.Core.emp))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.op_Star_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(87,6-87,8); use=Pulse.Lib.Core.fsti(87,6-87,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.slprop) (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Core.op_Star_Star @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.op_Star_Star @x0 @x1))
    :qid typing_Pulse.Lib.Core.op_Star_Star))
  :named typing_Pulse.Lib.Core.op_Star_Star))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.pure; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(81,4-81,8); use=Pulse.Lib.Core.fsti(81,4-81,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Pulse.Lib.Core.pure @x0) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.pure @x0))
    :qid typing_Pulse.Lib.Core.pure))
  :named typing_Pulse.Lib.Core.pure))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_Pulse.Lib.Core.slprop))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(73,4-73,12); use=Pulse.Lib.Core.fsti(73,4-73,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Core.slprop)
     (HasType (Pulse.Lib.Core.timeless @x0) Prims.prop))
    :pattern ((Pulse.Lib.Core.timeless @x0))
    :qid typing_Pulse.Lib.Core.timeless))
  :named typing_Pulse.Lib.Core.timeless))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless_emp; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Pulse.Lib.Core.timeless_emp
   (Prims.squash (Pulse.Lib.Core.timeless (Pulse.Lib.Core.emp Dummy_value))))
  :named typing_Pulse.Lib.Core.timeless_emp))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! (HasType Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref (Tm_type U_zero))
  :named typing_Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.ghost_pcm_ref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(30,4-30,17); use=Pulse.Lib.GhostPCMReference.fsti(30,4-30,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType (Pulse.Lib.GhostPCMReference.ghost_pcm_ref @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.GhostPCMReference.ghost_pcm_ref @u0 @x1 @x2))
    :qid typing_Pulse.Lib.GhostPCMReference.ghost_pcm_ref))
  :named typing_Pulse.Lib.GhostPCMReference.ghost_pcm_ref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.gref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(40,4-40,8); use=Pulse.Lib.GhostPCMReference.fsti(40,4-40,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType (Pulse.Lib.GhostPCMReference.gref @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.GhostPCMReference.gref @u0 @x1 @x2))
    :qid typing_Pulse.Lib.GhostPCMReference.gref))
  :named typing_Pulse.Lib.GhostPCMReference.gref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.pts_to; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(44,4-44,10); use=Pulse.Lib.GhostPCMReference.fsti(44,4-44,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 (Pulse.Lib.GhostPCMReference.gref @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType (Pulse.Lib.GhostPCMReference.pts_to @u0 @x1 @x2 @x3 @x4) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.GhostPCMReference.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.GhostPCMReference.pts_to))
  :named typing_Pulse.Lib.GhostPCMReference.pts_to))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostReference.pts_to; Namespace Pulse.Lib.GhostReference
(assert
 (! ;; def=Pulse.Lib.GhostReference.fst(29,4-29,10); use=Pulse.Lib.GhostReference.fst(29,4-29,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.GhostReference.ref @u0 @x1))
      (HasType @x3 PulseCore.FractionalPermission.perm)
      (HasType @x4 @x1))
     (HasType (Pulse.Lib.GhostReference.pts_to @u0 @x1 @x2 @x3 @x4) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.GhostReference.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.GhostReference.pts_to))
  :named typing_Pulse.Lib.GhostReference.pts_to))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostReference.ref; Namespace Pulse.Lib.GhostReference
(assert
 (! ;; def=Pulse.Lib.GhostReference.fst(25,4-25,7); use=Pulse.Lib.GhostReference.fst(25,4-25,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.Lib.GhostReference.ref @u0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.GhostReference.ref @u0 @x1))
    :qid typing_Pulse.Lib.GhostReference.ref))
  :named typing_Pulse.Lib.GhostReference.ref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(25,4-25,14); use=Pulse.Lib.PCM.Fraction.fst(25,4-25,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType
      (Pulse.Lib.PCM.Fraction.composable @u0 @x1)
      (FStar.PCM.symrel @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern ((Pulse.Lib.PCM.Fraction.composable @u0 @x1))
    :qid typing_Pulse.Lib.PCM.Fraction.composable))
  :named typing_Pulse.Lib.PCM.Fraction.composable))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.compose; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(31,4-31,11); use=Pulse.Lib.PCM.Fraction.fst(31,4-31,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))
      (HasType @x3 (Tm_refine_a423178f66df7d3425e096326839d148 @u0 @x1 @x2)))
     (HasType
      (Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3)
      (Pulse.Lib.PCM.Fraction.fractional @u0 @x1)))
    :pattern ((Pulse.Lib.PCM.Fraction.compose @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.PCM.Fraction.compose))
  :named typing_Pulse.Lib.PCM.Fraction.compose))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.fractional; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(24,4-24,14); use=Pulse.Lib.PCM.Fraction.fst(24,4-24,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.Lib.PCM.Fraction.fractional @u0 @x1) (Tm_type @u0)))
    :pattern ((Pulse.Lib.PCM.Fraction.fractional @u0 @x1))
    :qid typing_Pulse.Lib.PCM.Fraction.fractional))
  :named typing_Pulse.Lib.PCM.Fraction.fractional))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(37,4-37,12); use=Pulse.Lib.PCM.Fraction.fst(37,4-37,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType
      (Pulse.Lib.PCM.Fraction.pcm_frac @u0 @x1)
      (FStar.PCM.pcm @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern ((Pulse.Lib.PCM.Fraction.pcm_frac @u0 @x1))
    :qid typing_Pulse.Lib.PCM.Fraction.pcm_frac))
  :named typing_Pulse.Lib.PCM.Fraction.pcm_frac))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.perm_ok; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(63,4-63,11); use=Pulse.Lib.PCM.Fraction.fst(63,4-63,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Real.real)
     (HasType (Pulse.Lib.PCM.Fraction.perm_ok @x0) Prims.prop))
    :pattern ((Pulse.Lib.PCM.Fraction.perm_ok @x0))
    :qid typing_Pulse.Lib.PCM.Fraction.perm_ok))
  :named typing_Pulse.Lib.PCM.Fraction.perm_ok))
; free var typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named typing_PulseCore.FractionalPermission.perm))
; typing_Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.pcm_frac; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(47,21-47,25); use=Pulse.Lib.PCM.Fraction.fst(47,21-47,25)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac @u0 @x1)
     (Tm_arrow_261547a6f0b679477df69b0d911435bb @u0 @x1))
    :pattern ((Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac @u0 @x1))
    :qid typing_Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac))
  :named typing_Tm_abs_485b5a66c635d789aa8cd7b8f505e0ac))
; typing_Tm_abs_c0f00936dc2bba6ae112272ee018b263
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.composable; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! ;; def=Pulse.Lib.PCM.Fraction.fst(27,4-30,64); use=Pulse.Lib.PCM.Fraction.fst(27,4-30,64)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_c0f00936dc2bba6ae112272ee018b263 @u0 @x1)
     (Tm_arrow_c6088ecbaed1a835a4e997b6fa556488 @u0 @x1))
    :pattern ((Tm_abs_c0f00936dc2bba6ae112272ee018b263 @u0 @x1))
    :qid typing_Tm_abs_c0f00936dc2bba6ae112272ee018b263))
  :named typing_Tm_abs_c0f00936dc2bba6ae112272ee018b263))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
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
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (_: Pulse.Lib.GhostReference.ref a)
;   (_: PulseCore.FractionalPermission.perm)
;   (_: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Core.timeless (Pulse.Lib.GhostReference.pts_to _ _) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pts_to_timeless’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.GhostReference.fst(33,28-33,30)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=Pulse.Lib.GhostReference.fsti(54,10-54,36); use=Pulse.Lib.GhostReference.fst(33,28-33,30)
              (or
               label_2
               ;; def=Pulse.Lib.GhostReference.fsti(54,10-54,36); use=Pulse.Lib.GhostReference.fst(33,28-33,30)
               (Valid
                ;; def=Pulse.Lib.GhostReference.fsti(54,10-54,36); use=Pulse.Lib.GhostReference.fst(33,28-33,30)
                (Pulse.Lib.Core.timeless (Pulse.Lib.GhostReference.pts_to a @x0 @x1 @x2 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostReference.fst(33,28-33,30)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostReference.fst(33,28-33,30)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostReference.fst(33,28-33,30)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostReference.fst(33,28-33,30)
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

; QUERY ID: (Pulse.Lib.GhostReference.pts_to_timeless, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.PCM.__proj__Mkpcm__item__p (Universe Term Term) Term)
(declare-fun FStar.PCM.compatible (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.composable (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.op (Universe Term Term Term Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Tm_abs_a554333e41fe09d0a618a331aa416c78 (Term Universe Term Term Term) Term)
(declare-fun Tm_refine_e4bacacd37ffee86dbfec609a586dee4 (Universe Term Term Term) Term)
; Equation for FStar.PCM.compatible
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(91,4-91,14); use=FStar.PCM.fst(91,4-91,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4)
     (Prims.l_Exists @u0 @x1 (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u0 @x2 @x3 @x4)))
    :pattern ((FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
    :qid defn_equation_FStar.PCM.compatible))
  :named defn_equation_FStar.PCM.compatible))
; Equation for FStar.PCM.compatible
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(91,4-91,14); use=FStar.PCM.fst(91,4-91,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
     ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
     (exists ((@x5 Term))
      (! (and
        (HasType @x5 @x1)
        ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
        (Valid
         ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
         (FStar.PCM.composable @u0 @x1 @x2 @x3 @x5))
        ;; def=FStar.PCM.fst(93,30-93,49); use=FStar.PCM.fst(93,30-93,49)
        (= (FStar.PCM.op @u0 @x1 @x2 @x5 @x3) @x4))
       :qid equation_FStar.PCM.compatible.1)))
    :pattern ((FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.compatible))
  :named equation_FStar.PCM.compatible))
; Equation for FStar.PCM.composable
;;; Fact-ids: Name FStar.PCM.composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(82,4-82,14); use=FStar.PCM.fst(82,4-82,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.composable @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1)
        (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
       @x3)
      @x4))
    :pattern ((FStar.PCM.composable @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.composable))
  :named equation_FStar.PCM.composable))
; Equation for FStar.PCM.op
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,4-85,6); use=FStar.PCM.fst(85,4-85,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.op @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1)
        (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
       @x3)
      @x4))
    :pattern ((FStar.PCM.op @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.op))
  :named equation_FStar.PCM.op))
; haseq for Tm_refine_e4bacacd37ffee86dbfec609a586dee4
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named haseqTm_refine_e4bacacd37ffee86dbfec609a586dee4))
; interpretation_Tm_abs_a554333e41fe09d0a618a331aa416c78
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_and
      (FStar.PCM.composable @u2 @x1 @x3 @x4 @x0)
      (Prims.eq2 @u2 @x1 (FStar.PCM.op @u2 @x1 @x3 @x0 @x4) @x5)))
    :pattern ((ApplyTT (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_a554333e41fe09d0a618a331aa416c78))
  :named interpretation_Tm_abs_a554333e41fe09d0a618a331aa416c78))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.l_Exists @u0 @x1 (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u0 @x2 @x3 @x4)))
     ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
     (exists ((@x5 Term))
      (! (and
        (HasType @x5 @x1)
        ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
        (Valid
         ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
         (FStar.PCM.composable @u0 @x1 @x2 @x3 @x5))
        ;; def=FStar.PCM.fst(93,30-93,49); use=FStar.PCM.fst(93,30-93,49)
        (= (FStar.PCM.op @u0 @x1 @x2 @x5 @x3) @x4))
       :qid l_quant_interp_df6df40ca3308b5a7f817767e8aebc91.1)))
    :pattern
     ((Valid (Prims.l_Exists @u0 @x1 (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u0 @x2 @x3 @x4))))
    :qid l_quant_interp_df6df40ca3308b5a7f817767e8aebc91))
  :named l_quant_interp_df6df40ca3308b5a7f817767e8aebc91))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__p; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(70,2-70,3); use=FStar.PCM.fst(70,2-70,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2) (FStar.PCM.Mkpcm_@p @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@p))
  :named proj_equation_FStar.PCM.Mkpcm_@p))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(85,43-85,59)
      (Valid
       ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(85,43-85,59)
       (FStar.PCM.composable @u2 @x3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named refinement_interpretation_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__p; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(70,2-70,3); use=FStar.PCM.fst(70,2-70,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2) (FStar.PCM.pcm_ @u0 @x1)))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__p))
  :named typing_FStar.PCM.__proj__Mkpcm__item__p))
; free var typing
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(91,4-91,14); use=FStar.PCM.fst(91,4-91,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.compatible))
  :named typing_FStar.PCM.compatible))
; free var typing
;;; Fact-ids: Name FStar.PCM.composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(82,4-82,14); use=FStar.PCM.fst(82,4-82,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.PCM.composable @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.PCM.composable @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.composable))
  :named typing_FStar.PCM.composable))
; free var typing
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,4-85,6); use=FStar.PCM.fst(85,4-85,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3)))
     (HasType (FStar.PCM.op @u0 @x1 @x2 @x3 @x4) @x1))
    :pattern ((FStar.PCM.op @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.op))
  :named typing_FStar.PCM.op))
; free var typing
;;; Fact-ids: Name Prims.l_Exists; Namespace Prims
(assert
 (! ;; def=Prims.fst(477,11-477,19); use=Prims.fst(477,11-477,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0)))
     (HasType (Prims.l_Exists @u0 @x1 @x2) Prims.prop))
    :pattern ((Prims.l_Exists @u0 @x1 @x2))
    :qid typing_Prims.l_Exists))
  :named typing_Prims.l_Exists))
; typing_Tm_abs_a554333e41fe09d0a618a331aa416c78
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a554333e41fe09d0a618a331aa416c78 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_a554333e41fe09d0a618a331aa416c78))
  :named typing_Tm_abs_a554333e41fe09d0a618a331aa416c78))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (x: a)
;   (__:
;   Prims.squash (FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (x, 1.0R))
;         FStar.Pervasives.Native.None)).
;   FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac
;     (FStar.Pervasives.Native.Some (x, 1.0R))
;     (FStar.Pervasives.Native.Some (x, 1.0R))
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(40,3-40,67): check_return
; @Pulse.Lib.GhostReference.fst(40,3-40,67): Tm_Return
; @Pulse.Lib.GhostReference.fst(40,3-40,67): check_assert
; @Pulse.Lib.GhostReference.fst(40,3-40,67): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(40,3-40,67): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.full_values_compatible] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 @x0)
       (HasType
        @x2
        (Prims.squash
         (FStar.PCM.composable
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            @x1
            (BoxReal 1.0)))
          (FStar.Pervasives.Native.None
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm))))))
      ;; def=Pulse.Lib.GhostReference.fst(37,47-38,67); use=Pulse.Lib.GhostReference.fst(37,47-38,69)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(37,47-38,67); use=Pulse.Lib.GhostReference.fst(37,47-38,69)
       (Valid
        ;; def=Pulse.Lib.GhostReference.fst(37,47-38,67); use=Pulse.Lib.GhostReference.fst(37,47-38,69)
        (FStar.PCM.compatible
         a
         (Pulse.Lib.PCM.Fraction.fractional a @x0)
         (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
         (FStar.Pervasives.Native.Some
          a
          (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
          (FStar.Pervasives.Native.Mktuple2
           a
           U_zero
           @x0
           PulseCore.FractionalPermission.perm
           @x1
           (BoxReal 1.0)))
         (FStar.Pervasives.Native.Some
          a
          (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
          (FStar.Pervasives.Native.Mktuple2
           a
           U_zero
           @x0
           PulseCore.FractionalPermission.perm
           @x1
           (BoxReal 1.0)))))))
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

; QUERY ID: (Pulse.Lib.GhostReference.full_values_compatible, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (x: a)
;   (__:
;   Prims.squash (FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (x, 1.0R))
;         FStar.Pervasives.Native.None))
;   (_fret: Prims.unit)
;   (__:
;   Prims.squash (FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (x, 1.0R))
;         (FStar.Pervasives.Native.Some (x, 1.0R)))).
;   FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac
;     (FStar.Pervasives.Native.Some (x, 1.0R))
;     (FStar.Pervasives.Native.Some (x, 1.0R))
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(40,3-40,67): check_return
; @Pulse.Lib.GhostReference.fst(40,3-40,67): Tm_Return
; @Pulse.Lib.GhostReference.fst(40,3-40,67): check_assert
; @Pulse.Lib.GhostReference.fst(40,3-40,67): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(40,3-40,67): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.full_values_compatible] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 @x0)
       (HasType
        @x2
        (Prims.squash
         (FStar.PCM.composable
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            @x1
            (BoxReal 1.0)))
          (FStar.Pervasives.Native.None
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)))))
       (HasType @x3 Prims.unit)
       (HasType
        @x4
        (Prims.squash
         (FStar.PCM.compatible
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            @x1
            (BoxReal 1.0)))
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            @x1
            (BoxReal 1.0)))))))
      ;; def=Pulse.Lib.GhostReference.fst(37,47-38,67); use=Pulse.Lib.GhostReference.fst(37,47-38,69)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(37,47-38,67); use=Pulse.Lib.GhostReference.fst(37,47-38,69)
       (Valid
        ;; def=Pulse.Lib.GhostReference.fst(37,47-38,67); use=Pulse.Lib.GhostReference.fst(37,47-38,69)
        (FStar.PCM.compatible
         a
         (Pulse.Lib.PCM.Fraction.fractional a @x0)
         (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
         (FStar.Pervasives.Native.Some
          a
          (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
          (FStar.Pervasives.Native.Mktuple2
           a
           U_zero
           @x0
           PulseCore.FractionalPermission.perm
           @x1
           (BoxReal 1.0)))
         (FStar.Pervasives.Native.Some
          a
          (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
          (FStar.Pervasives.Native.Mktuple2
           a
           U_zero
           @x0
           PulseCore.FractionalPermission.perm
           @x1
           (BoxReal 1.0)))))))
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

; QUERY ID: (Pulse.Lib.GhostReference.full_values_compatible, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (x: a).
;   FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac
;     (FStar.Pervasives.Native.Some (x, 1.0R))
;     FStar.Pervasives.Native.None
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(40,3-40,67): check_assert
; @Pulse.Lib.GhostReference.fst(40,3-40,67): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(40,3-40,67): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.full_values_compatible] (...)’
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
      (and (HasType @x0 (Tm_type a)) (HasType @x1 @x0))
      ;; def=PulseCore.FractionalPermission.fst(34,5-34,9); use=Pulse.Lib.GhostReference.fst(37,47-40,66)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,5-34,9); use=Pulse.Lib.GhostReference.fst(37,47-40,66)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,5-34,9); use=Pulse.Lib.GhostReference.fst(37,47-40,66)
        (FStar.PCM.composable
         a
         (Pulse.Lib.PCM.Fraction.fractional a @x0)
         (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
         (FStar.Pervasives.Native.Some
          a
          (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
          (FStar.Pervasives.Native.Mktuple2
           a
           U_zero
           @x0
           PulseCore.FractionalPermission.perm
           @x1
           (BoxReal 1.0)))
         (FStar.Pervasives.Native.None
          a
          (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm))))))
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

; QUERY ID: (Pulse.Lib.GhostReference.full_values_compatible, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Nonempty.nonempty (Universe Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine@tok (Universe) Term)
(declare-fun Pulse.Lib.Raise.raisable (Universe Universe) Term)
(declare-fun Pulse.Lib.SmallType.small_type (Universe) Term)
; projectee: pcm a -> _: a -> Prims.prop
(declare-fun Tm_arrow_332060865f066facd747a5d9fce4066e (Universe) Term)
(declare-fun Tm_refine_1644f3f6678397262104aff4e87dd7c4 (Universe) Term)
(declare-fun Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 (Universe Universe) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_0e41bd5535a60f0356979a0b04aac177))
  :named @kick_partial_app_0e41bd5535a60f0356979a0b04aac177))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_subframe; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_446083375284ce3ccac9d7ed9c1402f0))
  :named @kick_partial_app_446083375284ce3ccac9d7ed9c1402f0))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.compose_frame_preserving_updates; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_82b53343c57e4526ce04778d45967c33))
  :named @kick_partial_app_82b53343c57e4526ce04778d45967c33))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.no_op_is_frame_preserving; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_85714b9340a4bfdcd1f384952d3dd7ee))
  :named @kick_partial_app_85714b9340a4bfdcd1f384952d3dd7ee))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_8daec4d9048149db5ac340660c253284))
  :named @kick_partial_app_8daec4d9048149db5ac340660c253284))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Fraction.mk_frame_preserving_upd_none; Namespace Pulse.Lib.PCM.Fraction
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_cb1cbee44e57365265c000845f29d42b))
  :named @kick_partial_app_cb1cbee44e57365265c000845f29d42b))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_e39de8fa8c83fe1c962f11e7cc182d47))
  :named @kick_partial_app_e39de8fa8c83fe1c962f11e7cc182d47))
; interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_332060865f066facd747a5d9fce4066e @u1))
     (and
      ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_332060865f066facd747a5d9fce4066e @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e))
; Equation for Pulse.Lib.SmallType.small_type
;;; Fact-ids: Name Pulse.Lib.SmallType.small_type; Namespace Pulse.Lib.SmallType
(assert
 (! ;; def=Pulse.Lib.SmallType.fst(21,4-21,14); use=Pulse.Lib.SmallType.fst(21,4-21,14)
  (forall ((@u0 Universe))
   (! (=
     (Pulse.Lib.SmallType.small_type @u0)
     (Pulse.Lib.Raise.raisable @u0 (U_succ (U_succ (U_succ U_zero)))))
    :pattern ((Pulse.Lib.SmallType.small_type @u0))
    :qid equation_Pulse.Lib.SmallType.small_type))
  :named equation_Pulse.Lib.SmallType.small_type))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0)
     (Tm_arrow_332060865f066facd747a5d9fce4066e @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm__item__refine))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm__item__refine))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Raise.raisable; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,4-22,12); use=Pulse.Lib.Raise.fsti(22,4-22,12)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Pulse.Lib.Raise.raisable @u0 @u1)
     (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1))
    :pattern ((Pulse.Lib.Raise.raisable @u0 @u1))
    :qid function_token_typing_Pulse.Lib.Raise.raisable))
  :named function_token_typing_Pulse.Lib.Raise.raisable))
; function token typing
;;; Fact-ids: Name Pulse.Lib.SmallType.small_type; Namespace Pulse.Lib.SmallType
(assert
 (! ;; def=Pulse.Lib.SmallType.fst(21,4-21,14); use=Pulse.Lib.SmallType.fst(21,4-21,14)
  (forall ((@u0 Universe))
   (! (HasType (Pulse.Lib.SmallType.small_type @u0) (Tm_refine_1644f3f6678397262104aff4e87dd7c4 @u0))
    :pattern ((Pulse.Lib.SmallType.small_type @u0))
    :qid function_token_typing_Pulse.Lib.SmallType.small_type))
  :named function_token_typing_Pulse.Lib.SmallType.small_type))
; haseq for Tm_refine_1644f3f6678397262104aff4e87dd7c4
;;; Fact-ids: Name Pulse.Lib.SmallType.small_type; Namespace Pulse.Lib.SmallType
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,15-22,54); use=Pulse.Lib.SmallType.fst(21,19-21,27)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_1644f3f6678397262104aff4e87dd7c4 @u0)))
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
    :pattern
     ((Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_1644f3f6678397262104aff4e87dd7c4 @u0))))
    :qid haseqTm_refine_1644f3f6678397262104aff4e87dd7c4))
  :named haseqTm_refine_1644f3f6678397262104aff4e87dd7c4))
; haseq for Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66
;;; Fact-ids: Name Pulse.Lib.Raise.raisable; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,15-22,54); use=Pulse.Lib.Raise.fsti(22,15-22,54)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1)))
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
    :pattern
     ((Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1))))
    :qid haseqTm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
  :named haseqTm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
; kinding_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2) (FStar.PCM.Mkpcm_@refine @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@refine))
  :named proj_equation_FStar.PCM.Mkpcm_@refine))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.SmallType.small_type; Namespace Pulse.Lib.SmallType
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,15-22,54); use=Pulse.Lib.SmallType.fst(21,19-21,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1644f3f6678397262104aff4e87dd7c4 @u2))
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      ;; def=Pulse.Lib.Raise.fsti(22,25-22,52); use=Pulse.Lib.SmallType.fst(21,19-21,27)
      (Valid
       ;; def=Pulse.Lib.Raise.fsti(22,25-22,52); use=Pulse.Lib.SmallType.fst(21,19-21,27)
       (FStar.Nonempty.nonempty
        (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ @u2))
        (Tm_type (U_max (U_succ (U_succ (U_succ U_zero))) @u2))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1644f3f6678397262104aff4e87dd7c4 @u2)))
    :qid refinement_interpretation_Tm_refine_1644f3f6678397262104aff4e87dd7c4))
  :named refinement_interpretation_Tm_refine_1644f3f6678397262104aff4e87dd7c4))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Raise.raisable; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,15-22,54); use=Pulse.Lib.Raise.fsti(22,15-22,54)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u2 @u3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      ;; def=Pulse.Lib.Raise.fsti(22,25-22,52); use=Pulse.Lib.Raise.fsti(22,25-22,52)
      (Valid
       ;; def=Pulse.Lib.Raise.fsti(22,25-22,52); use=Pulse.Lib.Raise.fsti(22,25-22,52)
       (FStar.Nonempty.nonempty (U_max (U_succ @u2) (U_succ @u3)) (Tm_type (U_max @u2 @u3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
  :named refinement_interpretation_Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.SmallType.small_type; Namespace Pulse.Lib.SmallType
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,15-22,54); use=Pulse.Lib.SmallType.fst(21,19-21,27)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_1644f3f6678397262104aff4e87dd7c4 @u0) (Tm_type (U_succ U_zero)))
    :pattern ((HasType (Tm_refine_1644f3f6678397262104aff4e87dd7c4 @u0) (Tm_type (U_succ U_zero))))
    :qid refinement_kinding_Tm_refine_1644f3f6678397262104aff4e87dd7c4))
  :named refinement_kinding_Tm_refine_1644f3f6678397262104aff4e87dd7c4))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Raise.raisable; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,15-22,54); use=Pulse.Lib.Raise.fsti(22,15-22,54)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1) (Tm_type (U_succ U_zero)))
    :pattern
     ((HasType (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1) (Tm_type (U_succ U_zero))))
    :qid refinement_kinding_Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
  :named refinement_kinding_Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__refine.1))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__refine))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm__item__refine))
; free var typing
;;; Fact-ids: Name FStar.Nonempty.nonempty; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(18,4-18,12); use=FStar.Nonempty.fsti(18,4-18,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Nonempty.nonempty @u0 @x1) Prims.prop))
    :pattern ((FStar.Nonempty.nonempty @u0 @x1))
    :qid typing_FStar.Nonempty.nonempty))
  :named typing_FStar.Nonempty.nonempty))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType
      (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
      (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0)))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__refine))
  :named typing_FStar.PCM.__proj__Mkpcm__item__refine))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Raise.raisable; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,4-22,12); use=Pulse.Lib.Raise.fsti(22,4-22,12)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Pulse.Lib.Raise.raisable @u0 @u1)
     (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1))
    :pattern ((Pulse.Lib.Raise.raisable @u0 @u1))
    :qid typing_Pulse.Lib.Raise.raisable))
  :named typing_Pulse.Lib.Raise.raisable))
; free var typing
;;; Fact-ids: Name Pulse.Lib.SmallType.small_type; Namespace Pulse.Lib.SmallType
(assert
 (! ;; def=Pulse.Lib.SmallType.fst(21,4-21,14); use=Pulse.Lib.SmallType.fst(21,4-21,14)
  (forall ((@u0 Universe))
   (! (HasType (Pulse.Lib.SmallType.small_type @u0) (Tm_refine_1644f3f6678397262104aff4e87dd7c4 @u0))
    :pattern ((Pulse.Lib.SmallType.small_type @u0))
    :qid typing_Pulse.Lib.SmallType.small_type))
  :named typing_Pulse.Lib.SmallType.small_type))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
  :named @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
; Encoding query formula : forall (a: Type)
;   (_: Pulse.Lib.SmallType.small_type)
;   (x: a)
;   (__: Prims.unit)
;   (__:
;   Prims.squash (FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (x, 1.0R))
;         (FStar.Pervasives.Native.Some (x, 1.0R)))).
;   Pulse.Lib.PCM.Fraction.pcm_frac.refine (FStar.Pervasives.Native.Some (x, 1.0R))
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(50,10-50,18): core_check_term_at_type
; @Pulse.Lib.GhostReference.fst(50,10-50,53): st
; @Pulse.Lib.GhostReference.fst(50,10-50,53): Tm_ST
; @Pulse.Lib.GhostReference.fst(49,27-52,3): check_bind
; @Pulse.Lib.GhostReference.fst(49,27-52,3): Tm_Bind
; @Pulse.Lib.GhostReference.fst(49,27-52,3): check_tot_bind
; @Pulse.Lib.GhostReference.fst(49,27-52,3): Tm_TotBind
; @Pulse.Lib.GhostReference.fst(49,2-52,3): check_bind
; @Pulse.Lib.GhostReference.fst(49,2-52,3): Tm_Bind
; @Pulse.Lib.GhostReference.fst(49,2-52,3): check_bind
; @Pulse.Lib.GhostReference.fst(49,2-52,3): Tm_Bind
; @Pulse.Lib.GhostReference.fst(49,2-52,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.alloc] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.SmallType.small_type a))
       (HasType @x2 @x0)
       (HasType @x3 Prims.unit)
       (HasType
        @x4
        (Prims.squash
         (FStar.PCM.compatible
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            @x2
            (BoxReal 1.0)))
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            @x2
            (BoxReal 1.0)))))))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(70,13-70,19); use=Pulse.Lib.GhostReference.fst(50,13-50,18)
      (or
       label_1
       ;; def=Pulse.Lib.GhostPCMReference.fsti(70,13-70,19); use=Pulse.Lib.GhostReference.fst(50,13-50,18)
       (Valid
        ;; def=Pulse.Lib.GhostPCMReference.fsti(70,13-70,19); use=Pulse.Lib.GhostReference.fst(50,13-50,18)
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm__item__refine@tok a)
           (Pulse.Lib.PCM.Fraction.fractional a @x0))
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0))
         (FStar.Pervasives.Native.Some
          a
          (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
          (FStar.Pervasives.Native.Mktuple2
           a
           U_zero
           @x0
           PulseCore.FractionalPermission.perm
           @x2
           (BoxReal 1.0)))))))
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

; QUERY ID: (Pulse.Lib.GhostReference.alloc, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (_: Pulse.Lib.SmallType.small_type)
;   (x: a)
;   (__: Prims.unit)
;   (__:
;   Prims.squash (FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (x, 1.0R))
;         (FStar.Pervasives.Native.Some (x, 1.0R))))
;   (r: Pulse.Lib.GhostPCMReference.gref Pulse.Lib.PCM.Fraction.pcm_frac).
;   Pulse.Lib.PCM.Fraction.perm_ok 1.0R
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(51,2-51,25): check_assert
; @Pulse.Lib.GhostReference.fst(51,2-51,25): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(49,27-52,3): check_bind
; @Pulse.Lib.GhostReference.fst(49,27-52,3): Tm_Bind
; @Pulse.Lib.GhostReference.fst(49,27-52,3): check_tot_bind
; @Pulse.Lib.GhostReference.fst(49,27-52,3): Tm_TotBind
; @Pulse.Lib.GhostReference.fst(49,2-52,3): check_bind
; @Pulse.Lib.GhostReference.fst(49,2-52,3): Tm_Bind
; @Pulse.Lib.GhostReference.fst(49,2-52,3): check_bind
; @Pulse.Lib.GhostReference.fst(49,2-52,3): Tm_Bind
; @Pulse.Lib.GhostReference.fst(49,2-52,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.alloc] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.SmallType.small_type a))
       (HasType @x2 @x0)
       (HasType @x3 Prims.unit)
       (HasType
        @x4
        (Prims.squash
         (FStar.PCM.compatible
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            @x2
            (BoxReal 1.0)))
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            @x2
            (BoxReal 1.0))))))
       (HasType
        @x5
        (Pulse.Lib.GhostPCMReference.gref
         a
         (Pulse.Lib.PCM.Fraction.fractional a @x0)
         (Pulse.Lib.PCM.Fraction.pcm_frac a @x0))))
      ;; def=Pulse.Lib.GhostReference.fst(51,18-51,22); use=Pulse.Lib.GhostReference.fst(30,37-51,22)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(51,18-51,22); use=Pulse.Lib.GhostReference.fst(30,37-51,22)
       (Valid
        ;; def=Pulse.Lib.GhostReference.fst(51,18-51,22); use=Pulse.Lib.GhostReference.fst(30,37-51,22)
        (Pulse.Lib.PCM.Fraction.perm_ok (BoxReal 1.0)))))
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

; QUERY ID: (Pulse.Lib.GhostReference.alloc, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun FStar.PCM.frame_compatible (Universe Term Term Term Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Tm_abs_5e34088d98854349f5dae273d3b32bf5 (Term Universe Term Term Term Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; Equation for FStar.PCM.frame_compatible
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(140,4-140,20); use=FStar.PCM.fst(140,4-140,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5)
     (Prims.l_Forall @u0 @x1 (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u0 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5))
    :qid defn_equation_FStar.PCM.frame_compatible))
  :named defn_equation_FStar.PCM.frame_compatible))
; Equation for FStar.PCM.frame_compatible
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(140,4-140,20); use=FStar.PCM.fst(140,4-140,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5))
     ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
     (forall ((@x6 Term))
      (! (implies
        (and
         (HasType @x6 @x1)
         ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
         (Valid
          ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
          (FStar.PCM.composable @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6))
         ;; def=FStar.PCM.fst(143,12-143,29); use=FStar.PCM.fst(143,12-143,29)
         (= @x4 (FStar.PCM.op @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6)))
        ;; def=FStar.PCM.fst(144,12-145,29); use=FStar.PCM.fst(144,12-145,29)
        (and
         ;; def=FStar.PCM.fst(144,12-144,32); use=FStar.PCM.fst(144,12-144,32)
         (Valid
          ;; def=FStar.PCM.fst(144,12-144,32); use=FStar.PCM.fst(144,12-144,32)
          (FStar.PCM.composable @u0 @x1 @x2 @x5 @x6))
         ;; def=FStar.PCM.fst(145,12-145,29); use=FStar.PCM.fst(145,12-145,29)
         (= @x4 (FStar.PCM.op @u0 @x1 @x2 @x5 @x6))))
       :pattern ((FStar.PCM.composable @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6))
       :qid equation_FStar.PCM.frame_compatible.1)))
    :pattern ((FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.PCM.frame_compatible))
  :named equation_FStar.PCM.frame_compatible))
; interpretation_Tm_abs_5e34088d98854349f5dae273d3b32bf5
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u2 @x3 @x4 @x5 @x6) @x0)
     (Prims.l_imp
      (Prims.l_and
       (FStar.PCM.composable @u2 @x1 @x3 (FStar.Ghost.reveal @u2 @x1 @x4) @x0)
       (Prims.eq2 @u2 @x1 @x5 (FStar.PCM.op @u2 @x1 @x3 (FStar.Ghost.reveal @u2 @x1 @x4) @x0)))
      (Prims.l_and
       (FStar.PCM.composable @u2 @x1 @x3 @x6 @x0)
       (Prims.eq2 @u2 @x1 @x5 (FStar.PCM.op @u2 @x1 @x3 @x6 @x0)))))
    :pattern ((ApplyTT (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_5e34088d98854349f5dae273d3b32bf5))
  :named interpretation_Tm_abs_5e34088d98854349f5dae273d3b32bf5))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.l_Forall @u0 @x1 (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u0 @x2 @x3 @x4 @x5)))
     ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
     (forall ((@x6 Term))
      (! (implies
        (and
         (HasType @x6 @x1)
         ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
         (Valid
          ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
          (FStar.PCM.composable @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6))
         ;; def=FStar.PCM.fst(143,12-143,29); use=FStar.PCM.fst(143,12-143,29)
         (= @x4 (FStar.PCM.op @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6)))
        ;; def=FStar.PCM.fst(144,12-145,29); use=FStar.PCM.fst(144,12-145,29)
        (and
         ;; def=FStar.PCM.fst(144,12-144,32); use=FStar.PCM.fst(144,12-144,32)
         (Valid
          ;; def=FStar.PCM.fst(144,12-144,32); use=FStar.PCM.fst(144,12-144,32)
          (FStar.PCM.composable @u0 @x1 @x2 @x5 @x6))
         ;; def=FStar.PCM.fst(145,12-145,29); use=FStar.PCM.fst(145,12-145,29)
         (= @x4 (FStar.PCM.op @u0 @x1 @x2 @x5 @x6))))
       :pattern ((FStar.PCM.composable @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6))
       :qid l_quant_interp_2c4088d37790534d9d0b3a3ee5ead7f7.1)))
    :pattern
     ((Valid
       (Prims.l_Forall @u0 @x1 (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u0 @x2 @x3 @x4 @x5))))
    :qid l_quant_interp_2c4088d37790534d9d0b3a3ee5ead7f7))
  :named l_quant_interp_2c4088d37790534d9d0b3a3ee5ead7f7))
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
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(140,4-140,20); use=FStar.PCM.fst(140,4-140,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 (FStar.Ghost.erased @u0 @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x1))
     (HasType (FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.PCM.frame_compatible))
  :named typing_FStar.PCM.frame_compatible))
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
; typing_Tm_abs_5e34088d98854349f5dae273d3b32bf5
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_5e34088d98854349f5dae273d3b32bf5))
  :named typing_Tm_abs_5e34088d98854349f5dae273d3b32bf5))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f596667124ddf161a4e057c16415a2de (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(80,8-80,29); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f596667124ddf161a4e057c16415a2de @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f596667124ddf161a4e057c16415a2de @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f596667124ddf161a4e057c16415a2de))
  :named refinement_kinding_Tm_refine_f596667124ddf161a4e057c16415a2de))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(80,8-80,29); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f596667124ddf161a4e057c16415a2de @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(80,12-80,22); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fsti(80,12-80,22); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
       (FStar.PCM.compatible
        @u2
        (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
        (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3)
        (FStar.Pervasives.Native.Some
         @u2
         (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm)
         (FStar.Pervasives.Native.Mktuple2
          @u2
          U_zero
          @x3
          PulseCore.FractionalPermission.perm
          (FStar.Ghost.reveal @u2 @x3 @x4)
          @x5))
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f596667124ddf161a4e057c16415a2de @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f596667124ddf161a4e057c16415a2de))
  :named refinement_interpretation_Tm_refine_f596667124ddf161a4e057c16415a2de))
; haseq for Tm_refine_f596667124ddf161a4e057c16415a2de
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(80,8-80,29); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f596667124ddf161a4e057c16415a2de @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_f596667124ddf161a4e057c16415a2de @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f596667124ddf161a4e057c16415a2de))
  :named haseqTm_refine_f596667124ddf161a4e057c16415a2de))
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (n: FStar.Ghost.erased a)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p))
;   (v:
;   Pulse.Lib.PCM.Fraction.fractional a
;     {FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac (FStar.Pervasives.Native.Some (n, p)) v}).
;   FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac (FStar.Pervasives.Native.Some (n, p)) v /\
;   FStar.PCM.frame_compatible Pulse.Lib.PCM.Fraction.pcm_frac
;     (FStar.Pervasives.Native.Some (n, p))
;     v
;     (FStar.Pervasives.Native.Some (n, p))
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(64,10-64,17): core_check_term_at_type
; @Pulse.Lib.GhostReference.fst(64,10-64,34): st
; @Pulse.Lib.GhostReference.fst(64,10-64,34): Tm_ST
; @Pulse.Lib.GhostReference.fst(63,33-68,24): check_bind
; @Pulse.Lib.GhostReference.fst(63,33-68,24): Tm_Bind
; @Pulse.Lib.GhostReference.fst(63,33-68,24): check_tot_bind
; @Pulse.Lib.GhostReference.fst(63,33-68,24): Tm_TotBind
; @Pulse.Lib.GhostReference.fst(63,2-63,32): check_assert
; @Pulse.Lib.GhostReference.fst(63,2-63,32): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(62,2-62,22): check_assert
; @Pulse.Lib.GhostReference.fst(62,2-62,22): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(62,2-68,24): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.read] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x2 (FStar.Ghost.erased a @x0))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x3)))
       (HasType @x5 (Tm_refine_f596667124ddf161a4e057c16415a2de a @x0 @x2 @x3)))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(81,21-82,55); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
      (and
       ;; def=Pulse.Lib.GhostPCMReference.fsti(81,21-81,31); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
       (or
        label_1
        ;; def=Pulse.Lib.GhostPCMReference.fsti(81,21-81,31); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
        (Valid
         ;; def=Pulse.Lib.GhostPCMReference.fsti(81,21-81,31); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
         (FStar.PCM.compatible
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x2)
            @x3))
          @x5)))
       ;; def=Pulse.Lib.GhostPCMReference.fsti(82,21-82,47); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
       (or
        label_2
        ;; def=Pulse.Lib.GhostPCMReference.fsti(82,21-82,47); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
        (Valid
         ;; def=Pulse.Lib.GhostPCMReference.fsti(82,21-82,47); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
         (FStar.PCM.frame_compatible
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Ghost.hide
           a
           (Pulse.Lib.PCM.Fraction.fractional a @x0)
           (FStar.Pervasives.Native.Some
            a
            (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
            (FStar.Pervasives.Native.Mktuple2
             a
             U_zero
             @x0
             PulseCore.FractionalPermission.perm
             (FStar.Ghost.reveal a @x0 @x2)
             @x3)))
          @x5
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x2)
            @x3)))))))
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

; QUERY ID: (Pulse.Lib.GhostReference.read, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
  :named @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
(declare-fun Tm_refine_92cf54cdce03edb9ba64af4f1544e83f (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_92cf54cdce03edb9ba64af4f1544e83f))
  :named refinement_kinding_Tm_refine_92cf54cdce03edb9ba64af4f1544e83f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
       (FStar.PCM.compatible
        @u2
        (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
        (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3)
        (FStar.Pervasives.Native.Some
         @u2
         (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm)
         (FStar.Pervasives.Native.Mktuple2
          @u2
          U_zero
          @x3
          PulseCore.FractionalPermission.perm
          (FStar.Ghost.reveal @u2 @x3 @x4)
          @x5))
        @x1))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2)
          (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
         (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3))
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_92cf54cdce03edb9ba64af4f1544e83f))
  :named refinement_interpretation_Tm_refine_92cf54cdce03edb9ba64af4f1544e83f))
; haseq for Tm_refine_92cf54cdce03edb9ba64af4f1544e83f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_92cf54cdce03edb9ba64af4f1544e83f))
  :named haseqTm_refine_92cf54cdce03edb9ba64af4f1544e83f))

; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (n: FStar.Ghost.erased a)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p))
;   (x:
;   v:
;   Pulse.Lib.PCM.Fraction.fractional a
;     { FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac (FStar.Pervasives.Native.Some (n, p)) v /\
;       Pulse.Lib.PCM.Fraction.pcm_frac.refine v })
;   (__:
;   Prims.squash (FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (n, p))
;         x)).
;   FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac (FStar.Pervasives.Native.Some (n, p)) x /\
;   Pulse.Lib.PCM.Fraction.pcm_frac.refine x ==>
;   Some? x
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(68,2-68,24): check_term_with_expected_type
; @Pulse.Lib.GhostReference.fst(68,2-68,24): check_return
; @Pulse.Lib.GhostReference.fst(68,2-68,24): Tm_Return
; @Pulse.Lib.GhostReference.fst(67,2-67,22): check_assert
; @Pulse.Lib.GhostReference.fst(67,2-67,22): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(66,2-66,24): check_assert
; @Pulse.Lib.GhostReference.fst(66,2-66,24): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(65,2-65,39): check_assert
; @Pulse.Lib.GhostReference.fst(65,2-65,39): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(63,33-68,24): check_bind
; @Pulse.Lib.GhostReference.fst(63,33-68,24): Tm_Bind
; @Pulse.Lib.GhostReference.fst(63,33-68,24): check_tot_bind
; @Pulse.Lib.GhostReference.fst(63,33-68,24): Tm_TotBind
; @Pulse.Lib.GhostReference.fst(63,2-63,32): check_assert
; @Pulse.Lib.GhostReference.fst(63,2-63,32): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(62,2-62,22): check_assert
; @Pulse.Lib.GhostReference.fst(62,2-62,22): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(62,2-68,24): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.read] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x2 (FStar.Ghost.erased a @x0))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x3)))
       (HasType @x5 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f a @x0 @x2 @x3))
       (HasType
        @x6
        (Prims.squash
         (FStar.PCM.compatible
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x2)
            @x3))
          @x5)))
       ;; def=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30); use=Pulse.Lib.GhostReference.fst(68,21-68,22)
       (Valid
        ;; def=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30); use=Pulse.Lib.GhostReference.fst(68,21-68,22)
        (FStar.PCM.compatible
         a
         (Pulse.Lib.PCM.Fraction.fractional a @x0)
         (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
         (FStar.Pervasives.Native.Some
          a
          (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
          (FStar.Pervasives.Native.Mktuple2
           a
           U_zero
           @x0
           PulseCore.FractionalPermission.perm
           (FStar.Ghost.reveal a @x0 @x2)
           @x3))
         @x5))
       ;; def=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48); use=Pulse.Lib.GhostReference.fst(68,21-68,22)
       (Valid
        ;; def=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48); use=Pulse.Lib.GhostReference.fst(68,21-68,22)
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm__item__refine@tok a)
           (Pulse.Lib.PCM.Fraction.fractional a @x0))
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0))
         @x5)))
      ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.GhostReference.fst(68,19-68,20)
      (or
       label_1
       ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.GhostReference.fst(68,19-68,20)
       (BoxBool_proj_0
        (FStar.Pervasives.Native.uu___is_Some
         a
         (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
         @x5))))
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

; QUERY ID: (Pulse.Lib.GhostReference.read, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___1
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Pervasives.Native.__proj__Some__item__v (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.fst (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.Native.fst@tok (Universe Universe) Term)
(declare-fun Pulse.Lib.Core.rewrites_to_p (Universe Term Term Term) Term)
; projectee: 'a & 'b -> 'a
(declare-fun Tm_arrow_ce39e16b8bf09895882542d44037788d (Universe Universe) Term)
(declare-fun Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb (Universe Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.Reflection.Typing.close_term_bs; Namespace FStar.Reflection.Typing
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.fst@tok @u0 @u1) @x2) @x3) @x4))
    :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_2a39b34ef69d720d1741f4febcc0bb30))
  :named @kick_partial_app_2a39b34ef69d720d1741f4febcc0bb30))
; interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ce39e16b8bf09895882542d44037788d @u1 @u2))
     (and
      ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x3))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d.2))
      ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ce39e16b8bf09895882542d44037788d @u1 @u2)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d))
; Equation for FStar.Pervasives.Native.fst
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.Native.fst))
  :named equation_FStar.Pervasives.Native.fst))
; Equation for Pulse.Lib.Core.rewrites_to_p
;;; Fact-ids: Name Pulse.Lib.Core.rewrites_to_p; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(799,4-799,17); use=Pulse.Lib.Core.fsti(799,4-799,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3) (Prims.eq2 @u0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.Core.rewrites_to_p))
  :named equation_Pulse.Lib.Core.rewrites_to_p))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.Pervasives.Native.fst@tok @u0 @u1)
     (Tm_arrow_ce39e16b8bf09895882542d44037788d @u0 @u1))
    :pattern ((FStar.Pervasives.Native.fst@tok @u0 @u1))
    :qid function_token_typing_FStar.Pervasives.Native.fst))
  :named function_token_typing_FStar.Pervasives.Native.fst))
; haseq for Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Pervasives.Native.option @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1))))
    :qid haseqTm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
  :named haseqTm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
; kinding_Tm_arrow_ce39e16b8bf09895882542d44037788d
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_ce39e16b8bf09895882542d44037788d @u0 @u1)
     (Tm_type (U_max (U_succ @u0) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_ce39e16b8bf09895882542d44037788d @u0 @u1)
       (Tm_type (U_max (U_succ @u0) (U_succ @u1)))))
    :qid kinding_Tm_arrow_ce39e16b8bf09895882542d44037788d))
  :named kinding_Tm_arrow_ce39e16b8bf09895882542d44037788d))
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
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,11-33,12); use=FStar.Pervasives.Native.fst(33,11-33,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Some__item__v @u0 @x1 @x2)
     (FStar.Pervasives.Native.Some_@v @x2))
    :pattern ((FStar.Pervasives.Native.__proj__Some__item__v @u0 @x1 @x2))
    :qid proj_equation_FStar.Pervasives.Native.Some_@v))
  :named proj_equation_FStar.Pervasives.Native.Some_@v))
; refinement_interpretation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.option @u2 @x3))
      ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
      (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
  :named refinement_interpretation_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
  :named refinement_kinding_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.fst@tok @u0 @u1) @x2) @x3) @x4)
       (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.fst@tok @u0 @u1) @x2) @x3) @x4))
      :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Pervasives.Native.fst.1))
    :pattern ((FStar.Pervasives.Native.fst@tok @u0 @u1))
    :qid token_correspondence_FStar.Pervasives.Native.fst))
  :named token_correspondence_FStar.Pervasives.Native.fst))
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
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,11-33,12); use=FStar.Pervasives.Native.fst(33,11-33,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1)))
     (HasType (FStar.Pervasives.Native.__proj__Some__item__v @u0 @x1 @x2) @x1))
    :pattern ((FStar.Pervasives.Native.__proj__Some__item__v @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.Native.__proj__Some__item__v))
  :named typing_FStar.Pervasives.Native.__proj__Some__item__v))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.fst))
  :named typing_FStar.Pervasives.Native.fst))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.rewrites_to_p; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(799,4-799,17); use=Pulse.Lib.Core.fsti(799,4-799,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 @x1))
     (HasType (Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((Pulse.Lib.Core.rewrites_to_p @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Core.rewrites_to_p))
  :named typing_Pulse.Lib.Core.rewrites_to_p))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
  :named @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
(declare-fun Tm_refine_92cf54cdce03edb9ba64af4f1544e83f (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_92cf54cdce03edb9ba64af4f1544e83f))
  :named refinement_kinding_Tm_refine_92cf54cdce03edb9ba64af4f1544e83f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
       (FStar.PCM.compatible
        @u2
        (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
        (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3)
        (FStar.Pervasives.Native.Some
         @u2
         (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm)
         (FStar.Pervasives.Native.Mktuple2
          @u2
          U_zero
          @x3
          PulseCore.FractionalPermission.perm
          (FStar.Ghost.reveal @u2 @x3 @x4)
          @x5))
        @x1))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2)
          (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
         (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3))
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_92cf54cdce03edb9ba64af4f1544e83f))
  :named refinement_interpretation_Tm_refine_92cf54cdce03edb9ba64af4f1544e83f))
; haseq for Tm_refine_92cf54cdce03edb9ba64af4f1544e83f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_92cf54cdce03edb9ba64af4f1544e83f))
  :named haseqTm_refine_92cf54cdce03edb9ba64af4f1544e83f))
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (n: FStar.Ghost.erased a)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p))
;   (x:
;   v:
;   Pulse.Lib.PCM.Fraction.fractional a
;     { FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac (FStar.Pervasives.Native.Some (n, p)) v /\
;       Pulse.Lib.PCM.Fraction.pcm_frac.refine v })
;   (__:
;   Prims.squash (FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (n, p))
;         x)).
;   Pulse.Lib.Core.rewrites_to_p (FStar.Pervasives.Native.fst x.v) n
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(68,2-68,24): check_return
; @Pulse.Lib.GhostReference.fst(68,2-68,24): Tm_Return
; @Pulse.Lib.GhostReference.fst(67,2-67,22): check_assert
; @Pulse.Lib.GhostReference.fst(67,2-67,22): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(66,2-66,24): check_assert
; @Pulse.Lib.GhostReference.fst(66,2-66,24): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(65,2-65,39): check_assert
; @Pulse.Lib.GhostReference.fst(65,2-65,39): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(63,33-68,24): check_bind
; @Pulse.Lib.GhostReference.fst(63,33-68,24): Tm_Bind
; @Pulse.Lib.GhostReference.fst(63,33-68,24): check_tot_bind
; @Pulse.Lib.GhostReference.fst(63,33-68,24): Tm_TotBind
; @Pulse.Lib.GhostReference.fst(63,2-63,32): check_assert
; @Pulse.Lib.GhostReference.fst(63,2-63,32): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(62,2-62,22): check_assert
; @Pulse.Lib.GhostReference.fst(62,2-62,22): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(62,2-68,24): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.read] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x2 (FStar.Ghost.erased a @x0))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x3)))
       (HasType @x5 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f a @x0 @x2 @x3))
       (HasType
        @x6
        (Prims.squash
         (FStar.PCM.compatible
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x2)
            @x3))
          @x5))))
      ;; def=Pulse.Lib.GhostReference.fst(59,22-68,22); use=Pulse.Lib.GhostReference.fst(57,33-68,22)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(59,22-68,22); use=Pulse.Lib.GhostReference.fst(57,33-68,22)
       (Valid
        ;; def=Pulse.Lib.GhostReference.fst(59,22-68,22); use=Pulse.Lib.GhostReference.fst(57,33-68,22)
        (Pulse.Lib.Core.rewrites_to_p
         a
         (FStar.Ghost.erased a @x0)
         (FStar.Ghost.hide
          a
          @x0
          (FStar.Pervasives.Native.fst
           a
           U_zero
           @x0
           PulseCore.FractionalPermission.perm
           (FStar.Pervasives.Native.__proj__Some__item__v
            a
            (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
            @x5)))
         @x2))))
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

; QUERY ID: (Pulse.Lib.GhostReference.read, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
  :named @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
(declare-fun Tm_refine_92cf54cdce03edb9ba64af4f1544e83f (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_92cf54cdce03edb9ba64af4f1544e83f))
  :named refinement_kinding_Tm_refine_92cf54cdce03edb9ba64af4f1544e83f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
       (FStar.PCM.compatible
        @u2
        (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
        (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3)
        (FStar.Pervasives.Native.Some
         @u2
         (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm)
         (FStar.Pervasives.Native.Mktuple2
          @u2
          U_zero
          @x3
          PulseCore.FractionalPermission.perm
          (FStar.Ghost.reveal @u2 @x3 @x4)
          @x5))
        @x1))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2)
          (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
         (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3))
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_92cf54cdce03edb9ba64af4f1544e83f))
  :named refinement_interpretation_Tm_refine_92cf54cdce03edb9ba64af4f1544e83f))
; haseq for Tm_refine_92cf54cdce03edb9ba64af4f1544e83f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_92cf54cdce03edb9ba64af4f1544e83f))
  :named haseqTm_refine_92cf54cdce03edb9ba64af4f1544e83f))
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (n: FStar.Ghost.erased a)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p))
;   (x:
;   v:
;   Pulse.Lib.PCM.Fraction.fractional a
;     { FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac (FStar.Pervasives.Native.Some (n, p)) v /\
;       Pulse.Lib.PCM.Fraction.pcm_frac.refine v })
;   (__:
;   Prims.squash (FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (n, p))
;         x))
;   (__: FStar.Ghost.erased a)
;   (__: Prims.squash (Pulse.Lib.Core.rewrites_to_p __ n)).
;   Pulse.Lib.Core.rewrites_to_p __ n
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(68,2-68,24): check_return
; @Pulse.Lib.GhostReference.fst(68,2-68,24): Tm_Return
; @Pulse.Lib.GhostReference.fst(67,2-67,22): check_assert
; @Pulse.Lib.GhostReference.fst(67,2-67,22): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(66,2-66,24): check_assert
; @Pulse.Lib.GhostReference.fst(66,2-66,24): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(65,2-65,39): check_assert
; @Pulse.Lib.GhostReference.fst(65,2-65,39): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(63,33-68,24): check_bind
; @Pulse.Lib.GhostReference.fst(63,33-68,24): Tm_Bind
; @Pulse.Lib.GhostReference.fst(63,33-68,24): check_tot_bind
; @Pulse.Lib.GhostReference.fst(63,33-68,24): Tm_TotBind
; @Pulse.Lib.GhostReference.fst(63,2-63,32): check_assert
; @Pulse.Lib.GhostReference.fst(63,2-63,32): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(62,2-62,22): check_assert
; @Pulse.Lib.GhostReference.fst(62,2-62,22): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(62,2-68,24): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.read] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x2 (FStar.Ghost.erased a @x0))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x3)))
       (HasType @x5 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f a @x0 @x2 @x3))
       (HasType
        @x6
        (Prims.squash
         (FStar.PCM.compatible
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x2)
            @x3))
          @x5)))
       (HasType @x7 (FStar.Ghost.erased a @x0))
       (HasType
        @x8
        (Prims.squash (Pulse.Lib.Core.rewrites_to_p a (FStar.Ghost.erased a @x0) @x7 @x2))))
      ;; def=Pulse.Lib.GhostReference.fst(59,22-60,26); use=Pulse.Lib.GhostReference.fst(59,15-60,26)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(59,22-60,26); use=Pulse.Lib.GhostReference.fst(59,15-60,26)
       (Valid
        ;; def=Pulse.Lib.GhostReference.fst(59,22-60,26); use=Pulse.Lib.GhostReference.fst(59,15-60,26)
        (Pulse.Lib.Core.rewrites_to_p a (FStar.Ghost.erased a @x0) @x7 @x2))))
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

; QUERY ID: (Pulse.Lib.GhostReference.read, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
  :named @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
(declare-fun Tm_refine_92cf54cdce03edb9ba64af4f1544e83f (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_92cf54cdce03edb9ba64af4f1544e83f))
  :named refinement_kinding_Tm_refine_92cf54cdce03edb9ba64af4f1544e83f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
       (FStar.PCM.compatible
        @u2
        (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
        (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3)
        (FStar.Pervasives.Native.Some
         @u2
         (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm)
         (FStar.Pervasives.Native.Mktuple2
          @u2
          U_zero
          @x3
          PulseCore.FractionalPermission.perm
          (FStar.Ghost.reveal @u2 @x3 @x4)
          @x5))
        @x1))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2)
          (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
         (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3))
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_92cf54cdce03edb9ba64af4f1544e83f))
  :named refinement_interpretation_Tm_refine_92cf54cdce03edb9ba64af4f1544e83f))
; haseq for Tm_refine_92cf54cdce03edb9ba64af4f1544e83f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_92cf54cdce03edb9ba64af4f1544e83f))
  :named haseqTm_refine_92cf54cdce03edb9ba64af4f1544e83f))
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (n: FStar.Ghost.erased a)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p))
;   (x:
;   v:
;   Pulse.Lib.PCM.Fraction.fractional a
;     { FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac (FStar.Pervasives.Native.Some (n, p)) v /\
;       Pulse.Lib.PCM.Fraction.pcm_frac.refine v })
;   (__:
;   Prims.squash (FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (n, p))
;         x)).
;   Pulse.Lib.PCM.Fraction.perm_ok p
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(67,2-67,22): check_assert
; @Pulse.Lib.GhostReference.fst(67,2-67,22): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(66,2-66,24): check_assert
; @Pulse.Lib.GhostReference.fst(66,2-66,24): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(65,2-65,39): check_assert
; @Pulse.Lib.GhostReference.fst(65,2-65,39): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(63,33-68,24): check_bind
; @Pulse.Lib.GhostReference.fst(63,33-68,24): Tm_Bind
; @Pulse.Lib.GhostReference.fst(63,33-68,24): check_tot_bind
; @Pulse.Lib.GhostReference.fst(63,33-68,24): Tm_TotBind
; @Pulse.Lib.GhostReference.fst(63,2-63,32): check_assert
; @Pulse.Lib.GhostReference.fst(63,2-63,32): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(62,2-62,22): check_assert
; @Pulse.Lib.GhostReference.fst(62,2-62,22): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(62,2-68,24): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.read] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x2 (FStar.Ghost.erased a @x0))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x3)))
       (HasType @x5 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f a @x0 @x2 @x3))
       (HasType
        @x6
        (Prims.squash
         (FStar.PCM.compatible
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x2)
            @x3))
          @x5))))
      ;; def=Pulse.Lib.GhostReference.fst(67,18-67,19); use=Pulse.Lib.GhostReference.fst(30,37-67,19)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(67,18-67,19); use=Pulse.Lib.GhostReference.fst(30,37-67,19)
       (Valid
        ;; def=Pulse.Lib.GhostReference.fst(67,18-67,19); use=Pulse.Lib.GhostReference.fst(30,37-67,19)
        (Pulse.Lib.PCM.Fraction.perm_ok @x3))))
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

; QUERY ID: (Pulse.Lib.GhostReference.read, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
  :named @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
(declare-fun Tm_refine_92cf54cdce03edb9ba64af4f1544e83f (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_92cf54cdce03edb9ba64af4f1544e83f))
  :named refinement_kinding_Tm_refine_92cf54cdce03edb9ba64af4f1544e83f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
       (FStar.PCM.compatible
        @u2
        (Pulse.Lib.PCM.Fraction.fractional @u2 @x3)
        (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3)
        (FStar.Pervasives.Native.Some
         @u2
         (FStar.Pervasives.Native.tuple2 @u2 U_zero @x3 PulseCore.FractionalPermission.perm)
         (FStar.Pervasives.Native.Mktuple2
          @u2
          U_zero
          @x3
          PulseCore.FractionalPermission.perm
          (FStar.Ghost.reveal @u2 @x3 @x4)
          @x5))
        @x1))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2)
          (Pulse.Lib.PCM.Fraction.fractional @u2 @x3))
         (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x3))
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_92cf54cdce03edb9ba64af4f1544e83f))
  :named refinement_interpretation_Tm_refine_92cf54cdce03edb9ba64af4f1544e83f))
; haseq for Tm_refine_92cf54cdce03edb9ba64af4f1544e83f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52); use=Pulse.Lib.GhostReference.fst(64,13-64,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.Fraction.fractional @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_92cf54cdce03edb9ba64af4f1544e83f))
  :named haseqTm_refine_92cf54cdce03edb9ba64af4f1544e83f))
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (n: FStar.Ghost.erased a)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p))
;   (x:
;   v:
;   Pulse.Lib.PCM.Fraction.fractional a
;     { FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac (FStar.Pervasives.Native.Some (n, p)) v /\
;       Pulse.Lib.PCM.Fraction.pcm_frac.refine v }).
;   FStar.PCM.compatible Pulse.Lib.PCM.Fraction.pcm_frac (FStar.Pervasives.Native.Some (n, p)) x
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(65,2-65,39): check_assert
; @Pulse.Lib.GhostReference.fst(65,2-65,39): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(63,33-68,24): check_bind
; @Pulse.Lib.GhostReference.fst(63,33-68,24): Tm_Bind
; @Pulse.Lib.GhostReference.fst(63,33-68,24): check_tot_bind
; @Pulse.Lib.GhostReference.fst(63,33-68,24): Tm_TotBind
; @Pulse.Lib.GhostReference.fst(63,2-63,32): check_assert
; @Pulse.Lib.GhostReference.fst(63,2-63,32): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(62,2-62,22): check_assert
; @Pulse.Lib.GhostReference.fst(62,2-62,22): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(62,2-68,24): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.read] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x2 (FStar.Ghost.erased a @x0))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x3)))
       (HasType @x5 (Tm_refine_92cf54cdce03edb9ba64af4f1544e83f a @x0 @x2 @x3)))
      ;; def=Pulse.Lib.GhostReference.fst(57,33-65,38); use=Pulse.Lib.GhostReference.fst(30,14-65,38)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(57,33-65,38); use=Pulse.Lib.GhostReference.fst(30,14-65,38)
       (Valid
        ;; def=Pulse.Lib.GhostReference.fst(57,33-65,38); use=Pulse.Lib.GhostReference.fst(30,14-65,38)
        (FStar.PCM.compatible
         a
         (Pulse.Lib.PCM.Fraction.fractional a @x0)
         (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
         (FStar.Pervasives.Native.Some
          a
          (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
          (FStar.Pervasives.Native.Mktuple2
           a
           U_zero
           @x0
           PulseCore.FractionalPermission.perm
           (FStar.Ghost.reveal a @x0 @x2)
           @x3))
         @x5))))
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

; QUERY ID: (Pulse.Lib.GhostReference.read, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (x: FStar.Ghost.erased a)
;   (n: FStar.Ghost.erased a)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok 1.0R))
;   (__: Prims.unit).
;   Pulse.Lib.PCM.Fraction.perm_ok 1.0R
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(83,2-83,23): check_assert
; @Pulse.Lib.GhostReference.fst(83,2-83,23): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(82,2-83,24): check_bind
; @Pulse.Lib.GhostReference.fst(82,2-83,24): Tm_Bind
; @Pulse.Lib.GhostReference.fst(82,2-83,24): check_bind
; @Pulse.Lib.GhostReference.fst(82,2-83,24): Tm_Bind
; @Pulse.Lib.GhostReference.fst(81,2-81,32): check_assert
; @Pulse.Lib.GhostReference.fst(81,2-81,32): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(80,2-80,25): check_assert
; @Pulse.Lib.GhostReference.fst(80,2-80,25): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(80,2-83,24): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.op_Colon_Equals] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x2 (FStar.Ghost.erased a @x0))
       (HasType @x3 (FStar.Ghost.erased a @x0))
       (HasType @x4 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok (BoxReal 1.0))))
       (HasType @x5 Prims.unit))
      ;; def=Pulse.Lib.GhostReference.fst(83,17-83,21); use=Pulse.Lib.GhostReference.fst(30,37-83,21)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(83,17-83,21); use=Pulse.Lib.GhostReference.fst(30,37-83,21)
       (Valid
        ;; def=Pulse.Lib.GhostReference.fst(83,17-83,21); use=Pulse.Lib.GhostReference.fst(30,37-83,21)
        (Pulse.Lib.PCM.Fraction.perm_ok (BoxReal 1.0)))))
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

; QUERY ID: (Pulse.Lib.GhostReference.op_Colon_Equals, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Real.op_Slash_Dot (Term Term) Term)
(declare-fun Tm_refine_9e0f88e4acb351412af94f4da769e2c3 () Term)
; haseq for Tm_refine_9e0f88e4acb351412af94f4da769e2c3
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
   (Valid (Prims.hasEq U_zero FStar.Real.real)))
  :named haseqTm_refine_9e0f88e4acb351412af94f4da769e2c3))
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(39,6-39,8); use=FStar.Real.fsti(39,6-39,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (not (= (BoxReal_proj_0 @x1) 0))
     (= (FStar.Real.op_Slash_Dot @x0 @x1) (BoxReal (/ (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))))
    :pattern ((FStar.Real.op_Slash_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Slash_Dot))
  :named primitive_FStar.Real.op_Slash_Dot))
; refinement_interpretation
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(39,21-39,39); use=FStar.Real.fsti(39,21-39,39)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_9e0f88e4acb351412af94f4da769e2c3)
     (and
      (HasTypeFuel @u0 @x1 FStar.Real.real)
      ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Real.fsti(39,28-39,38)
      (not
       ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Real.fsti(39,28-39,38)
       (= @x1 (BoxReal 0.0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
    :qid refinement_interpretation_Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
  :named refinement_interpretation_Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
; refinement kinding
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! (HasType Tm_refine_9e0f88e4acb351412af94f4da769e2c3 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(39,6-39,8); use=FStar.Real.fsti(39,6-39,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
     (HasType (FStar.Real.op_Slash_Dot @x0 @x1) FStar.Real.real))
    :pattern ((FStar.Real.op_Slash_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Slash_Dot))
  :named typing_FStar.Real.op_Slash_Dot))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (v: FStar.Ghost.erased a)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.unit).
;   p /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fsti(92,14-93,17): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.GhostReference.fsti(89,0-93,37): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x2 (FStar.Ghost.erased a @x0))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0)) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.GhostReference.0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Real.op_Star_Dot (Term Term) Term)
; Constructor
(declare-fun Pulse.Class.PtsTo.Frac (Universe Term Term Term) Term)
; Projector
(declare-fun Pulse.Class.PtsTo.Frac_@0 (Term) Universe)
; Projector
(declare-fun Pulse.Class.PtsTo.Frac_@_1 (Term) Term)
; Projector
(declare-fun Pulse.Class.PtsTo.Frac_@a (Term) Term)
; Projector
(declare-fun Pulse.Class.PtsTo.Frac_@f (Term) Term)
; Constructor
(declare-fun Pulse.Class.PtsTo.Mkhas_pts_to (Universe Universe Term Term Term) Term)
; Projector
(declare-fun Pulse.Class.PtsTo.Mkhas_pts_to_@0 (Term) Universe)
; Projector
(declare-fun Pulse.Class.PtsTo.Mkhas_pts_to_@1 (Term) Universe)
; Projector
(declare-fun Pulse.Class.PtsTo.Mkhas_pts_to_@p (Term) Term)
; Projector
(declare-fun Pulse.Class.PtsTo.Mkhas_pts_to_@pts_to (Term) Term)
; Projector
(declare-fun Pulse.Class.PtsTo.Mkhas_pts_to_@r (Term) Term)
(declare-fun
 Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to
 (Universe Universe Term Term Term)
 Term)
(declare-fun Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to@tok (Universe Universe) Term)
; Constructor
(declare-fun Pulse.Class.PtsTo.frac (Universe Term) Term)
; token
(declare-fun Pulse.Class.PtsTo.frac@tok (Universe) Term)
; Constructor
(declare-fun Pulse.Class.PtsTo.has_pts_to (Universe Universe Term Term) Term)
; token
(declare-fun Pulse.Class.PtsTo.has_pts_to@tok (Universe Universe) Term)
(declare-fun
 Pulse.Class.PtsTo.op_Bar_Subtraction_Greater
 (Universe Universe Term Term Term Term Term)
 Term)
(declare-fun Pulse.Class.PtsTo.pts_to (Universe Universe Term) Term)
(declare-fun Pulse.Class.PtsTo.pts_to@tok (Universe Universe) Term)
(declare-fun Pulse.Class.PtsTo.pts_to_erased (Universe Universe Term Term Term) Term)
(declare-fun Pulse.Class.PtsTo.pts_to_frac (Universe Universe Term Term Term) Term)
(declare-fun Pulse.Lib.GhostReference.has_pts_to_ref (Universe Term) Term)
(declare-fun Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0 (Universe Universe Term) Term)
(declare-fun Tm_abs_7149018e87410ba489cccc83b2d3ee99 (Universe Term) Term)
(declare-fun Tm_abs_8c1818fddad5ac6399541e02b038c495 (Term Universe Term Universe Term) Term)
(declare-fun Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46 (Term Universe Term Universe Term) Term)
; {| projectee: has_pts_to p r |} -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8 (Universe Universe Term Term) Term)
; {| projectee: has_pts_to p r |} -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3 (Universe Universe) Term)
; _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_52192ccf60b005b8beaea0609420ebda (Term Term Universe Universe) Term)
; p: p -> _: frac a -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_68c5247a85ffe06dab8dc698579262a7 (Term Universe Term Universe) Term)
; r: ref a -> v: a -> slprop
(declare-fun Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6 (Universe Term) Term)
; {| projectee: has_pts_to p r |} -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_9951c26a48dd045e26a4fece2070cb89 (Universe Universe Term) Term)
; {| projectee: has_pts_to p r |} -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_c41dce418778d7fc66e83f72373dc1fd (Universe Universe Term) Term)
; projectee: has_pts_to p r -> _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0 (Universe Universe) Term)
; _: p -> _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_c96d1222240cb642cd6be6c3fe727663 (Term Term Universe Universe) Term)
; r: p -> v: FStar.Ghost.erased r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b (Term Universe Term Universe) Term)
; _: r -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_e725f15dd8917c70926d02c810bc8038 (Term Universe) Term)
; Discriminator definition
(define-fun is-Pulse.Class.PtsTo.Frac ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 171)
  (=
   __@x0
   (Pulse.Class.PtsTo.Frac
    (Pulse.Class.PtsTo.Frac_@0 __@x0)
    (Pulse.Class.PtsTo.Frac_@a __@x0)
    (Pulse.Class.PtsTo.Frac_@f __@x0)
    (Pulse.Class.PtsTo.Frac_@_1 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Class.PtsTo.Mkhas_pts_to ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 110)
  (=
   __@x0
   (Pulse.Class.PtsTo.Mkhas_pts_to
    (Pulse.Class.PtsTo.Mkhas_pts_to_@0 __@x0)
    (Pulse.Class.PtsTo.Mkhas_pts_to_@1 __@x0)
    (Pulse.Class.PtsTo.Mkhas_pts_to_@p __@x0)
    (Pulse.Class.PtsTo.Mkhas_pts_to_@r __@x0)
    (Pulse.Class.PtsTo.Mkhas_pts_to_@pts_to __@x0)))))
; kick_partial_app
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_frac; Namespace Pulse.Class.PtsTo
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_16135b4ac8a3acc123735c06debbb846))
  :named @kick_partial_app_16135b4ac8a3acc123735c06debbb846))
; kick_partial_app
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_erased; Namespace Pulse.Class.PtsTo
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (= (Pulse.Class.PtsTo.pts_to @u0 @u1 @x2) (ApplyTT (Pulse.Class.PtsTo.pts_to@tok @u0 @u1) @x2))
    :pattern ((Pulse.Class.PtsTo.pts_to @u0 @u1 @x2))
    :qid @kick_partial_app_213a4731327c7081c5e01eb900261a2d))
  :named @kick_partial_app_213a4731327c7081c5e01eb900261a2d))
; kick_partial_app
;;; Fact-ids: Name Pulse.Class.PtsTo.live; Namespace Pulse.Class.PtsTo
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (= (Pulse.Class.PtsTo.pts_to @u0 @u1 @x2) (ApplyTT (Pulse.Class.PtsTo.pts_to@tok @u0 @u1) @x2))
    :pattern ((Pulse.Class.PtsTo.pts_to @u0 @u1 @x2))
    :qid @kick_partial_app_2ae6968e28ebe2bbed2066a5ce6ee942))
  :named @kick_partial_app_2ae6968e28ebe2bbed2066a5ce6ee942))
; kick_partial_app
;;; Fact-ids: Name Pulse.Class.PtsTo.op_Bar_Subtraction_Greater; Namespace Pulse.Class.PtsTo
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (= (Pulse.Class.PtsTo.pts_to @u0 @u1 @x2) (ApplyTT (Pulse.Class.PtsTo.pts_to@tok @u0 @u1) @x2))
    :pattern ((Pulse.Class.PtsTo.pts_to @u0 @u1 @x2))
    :qid @kick_partial_app_3435fb14eb7380da0dfef71e97c10570))
  :named @kick_partial_app_3435fb14eb7380da0dfef71e97c10570))
; kick_partial_app
;;; Fact-ids: Name Pulse.Class.PtsTo.value_of; Namespace Pulse.Class.PtsTo
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (= (Pulse.Class.PtsTo.pts_to @u0 @u1 @x2) (ApplyTT (Pulse.Class.PtsTo.pts_to@tok @u0 @u1) @x2))
    :pattern ((Pulse.Class.PtsTo.pts_to @u0 @u1 @x2))
    :qid @kick_partial_app_e39be103d36a722857fef72efc9226c6))
  :named @kick_partial_app_e39be103d36a722857fef72efc9226c6))
; interpretation_Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8 @u1 @u2 @x3 @x4))
     (and
      ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Pulse.Class.PtsTo.has_pts_to @u1 @u2 @x3 @x4))
         (HasType (ApplyTT @x0 @x5) (Tm_arrow_52192ccf60b005b8beaea0609420ebda @x3 @x4 @u2 @u1)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8 @u1 @u2 @x3 @x4)))
    :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8))
  :named Pulse.Class.PtsTo_interpretation_Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8))
; interpretation_Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3 @u1 @u2))
     (and
      ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_type @u1))
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_c41dce418778d7fc66e83f72373dc1fd @u2 @u1 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3 @u1 @u2)))
    :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3))
  :named Pulse.Class.PtsTo_interpretation_Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3))
; interpretation_Tm_arrow_52192ccf60b005b8beaea0609420ebda
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,18-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_52192ccf60b005b8beaea0609420ebda @x1 @x2 @u3 @u4))
     (and
      ;; def=Pulse.Class.PtsTo.fst(14,18-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (Tm_arrow_e725f15dd8917c70926d02c810bc8038 @x2 @u3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_52192ccf60b005b8beaea0609420ebda.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_52192ccf60b005b8beaea0609420ebda @x1 @x2 @u3 @u4)))
    :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_52192ccf60b005b8beaea0609420ebda))
  :named Pulse.Class.PtsTo_interpretation_Tm_arrow_52192ccf60b005b8beaea0609420ebda))
; interpretation_Tm_arrow_68c5247a85ffe06dab8dc698579262a7
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(16,39-38,23); use=Pulse.Class.PtsTo.fst(38,50-39,61)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_68c5247a85ffe06dab8dc698579262a7 @x1 @u2 @x3 @u4))
     (and
      ;; def=Pulse.Class.PtsTo.fst(16,39-38,23); use=Pulse.Class.PtsTo.fst(38,50-39,61)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x5 @x1)
          (HasType @x6 PulseCore.FractionalPermission.perm)
          (HasType @x7 (Pulse.Class.PtsTo.frac @u2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_68c5247a85ffe06dab8dc698579262a7.1))
      (IsTotFun @x0)
      ;; def=Pulse.Class.PtsTo.fst(16,39-38,23); use=Pulse.Class.PtsTo.fst(38,50-39,61)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_68c5247a85ffe06dab8dc698579262a7.2))
      ;; def=Pulse.Class.PtsTo.fst(16,39-38,23); use=Pulse.Class.PtsTo.fst(38,50-39,61)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 PulseCore.FractionalPermission.perm))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_68c5247a85ffe06dab8dc698579262a7.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_68c5247a85ffe06dab8dc698579262a7 @x1 @u2 @x3 @u4)))
    :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_68c5247a85ffe06dab8dc698579262a7))
  :named Pulse.Class.PtsTo_interpretation_Tm_arrow_68c5247a85ffe06dab8dc698579262a7))
; interpretation_Tm_arrow_9951c26a48dd045e26a4fece2070cb89
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9951c26a48dd045e26a4fece2070cb89 @u1 @u2 @x3))
     (and
      ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Pulse.Class.PtsTo.has_pts_to @u2 @u1 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_arrow_52192ccf60b005b8beaea0609420ebda @x3 @x4 @u1 @u2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_9951c26a48dd045e26a4fece2070cb89.1))
      (IsTotFun @x0)
      ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_9951c26a48dd045e26a4fece2070cb89.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9951c26a48dd045e26a4fece2070cb89 @u1 @u2 @x3)))
    :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_9951c26a48dd045e26a4fece2070cb89))
  :named Pulse.Class.PtsTo_interpretation_Tm_arrow_9951c26a48dd045e26a4fece2070cb89))
; interpretation_Tm_arrow_c41dce418778d7fc66e83f72373dc1fd
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c41dce418778d7fc66e83f72373dc1fd @u1 @u2 @x3))
     (and
      ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_type @u1))
         (HasType (ApplyTT @x0 @x4) (Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8 @u2 @u1 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_c41dce418778d7fc66e83f72373dc1fd.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c41dce418778d7fc66e83f72373dc1fd @u1 @u2 @x3)))
    :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_c41dce418778d7fc66e83f72373dc1fd))
  :named Pulse.Class.PtsTo_interpretation_Tm_arrow_c41dce418778d7fc66e83f72373dc1fd))
; interpretation_Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0
;;; Fact-ids: Name Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,6-16,59)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0 @u1 @u2))
     (and
      ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,6-16,59)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Pulse.Class.PtsTo.has_pts_to @u1 @u2 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)
          (Tm_arrow_c96d1222240cb642cd6be6c3fe727663 @x3 @x4 @u1 @u2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0.1))
      (IsTotFun @x0)
      ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,6-16,59)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0.2))
      ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,6-16,59)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0 @u1 @u2)))
    :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0))
  :named Pulse.Class.PtsTo_interpretation_Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0))
; interpretation_Tm_arrow_c96d1222240cb642cd6be6c3fe727663
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,18-16,59); use=Pulse.Class.PtsTo.fst(16,11-16,59)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c96d1222240cb642cd6be6c3fe727663 @x1 @x2 @u3 @u4))
     (and
      ;; def=Pulse.Class.PtsTo.fst(14,18-16,59); use=Pulse.Class.PtsTo.fst(16,11-16,59)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 PulseCore.FractionalPermission.perm) (HasType @x7 @x2))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_c96d1222240cb642cd6be6c3fe727663.1))
      (IsTotFun @x0)
      ;; def=Pulse.Class.PtsTo.fst(14,18-16,59); use=Pulse.Class.PtsTo.fst(16,11-16,59)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_c96d1222240cb642cd6be6c3fe727663.2))
      ;; def=Pulse.Class.PtsTo.fst(14,18-16,59); use=Pulse.Class.PtsTo.fst(16,11-16,59)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 PulseCore.FractionalPermission.perm))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_c96d1222240cb642cd6be6c3fe727663.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c96d1222240cb642cd6be6c3fe727663 @x1 @x2 @u3 @u4)))
    :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_c96d1222240cb642cd6be6c3fe727663))
  :named Pulse.Class.PtsTo_interpretation_Tm_arrow_c96d1222240cb642cd6be6c3fe727663))
; interpretation_Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_erased; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=FStar.Ghost.fsti(53,28-53,36); use=Pulse.Class.PtsTo.fst(29,70-30,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b @x1 @u2 @x3 @u4))
     (and
      ;; def=FStar.Ghost.fsti(53,28-53,36); use=Pulse.Class.PtsTo.fst(29,70-30,50)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x5 @x1)
          (HasType @x6 PulseCore.FractionalPermission.perm)
          (HasType @x7 (FStar.Ghost.erased @u2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b.1))
      (IsTotFun @x0)
      ;; def=FStar.Ghost.fsti(53,28-53,36); use=Pulse.Class.PtsTo.fst(29,70-30,50)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b.2))
      ;; def=FStar.Ghost.fsti(53,28-53,36); use=Pulse.Class.PtsTo.fst(29,70-30,50)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 PulseCore.FractionalPermission.perm))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b @x1 @u2 @x3 @u4)))
    :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b))
  :named Pulse.Class.PtsTo_interpretation_Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b))
; interpretation_Tm_arrow_e725f15dd8917c70926d02c810bc8038
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,20-16,59); use=Pulse.Class.PtsTo.fst(14,20-16,8)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e725f15dd8917c70926d02c810bc8038 @x1 @u2))
     (and
      ;; def=Pulse.Class.PtsTo.fst(14,20-16,59); use=Pulse.Class.PtsTo.fst(14,20-16,8)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 PulseCore.FractionalPermission.perm)
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_e725f15dd8917c70926d02c810bc8038.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e725f15dd8917c70926d02c810bc8038 @x1 @u2)))
    :qid Pulse.Class.PtsTo_interpretation_Tm_arrow_e725f15dd8917c70926d02c810bc8038))
  :named Pulse.Class.PtsTo_interpretation_Tm_arrow_e725f15dd8917c70926d02c810bc8038))
; interpretation_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13
;;; Fact-ids: Name Pulse.Lib.Core.op_exists_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(95,18-95,40); use=Pulse.Lib.Core.fsti(95,29-95,40)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u2))
     (and
      ;; def=Pulse.Lib.Core.fsti(95,18-95,40); use=Pulse.Lib.Core.fsti(95,29-95,40)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Core_interpretation_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u2)))
    :qid Pulse.Lib.Core_interpretation_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13))
  :named Pulse.Lib.Core_interpretation_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13))
; interpretation_Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6
;;; Fact-ids: Name Pulse.Lib.GhostReference.has_pts_to_ref; Namespace Pulse.Lib.GhostReference
(assert
 (! ;; def=Pulse.Lib.GhostReference.fsti(46,25-46,26); use=Pulse.Lib.GhostReference.fsti(46,55-47,41)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6 @u1 @x2))
     (and
      ;; def=Pulse.Lib.GhostReference.fsti(46,25-46,26); use=Pulse.Lib.GhostReference.fsti(46,55-47,41)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Pulse.Lib.GhostReference.ref @u1 @x2))
          (HasType @x4 PulseCore.FractionalPermission.perm)
          (HasType @x5 @x2))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid Pulse.Lib.GhostReference_interpretation_Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.GhostReference.fsti(46,25-46,26); use=Pulse.Lib.GhostReference.fsti(46,55-47,41)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Pulse.Lib.GhostReference.ref @u1 @x2)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.GhostReference_interpretation_Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6.2))
      ;; def=Pulse.Lib.GhostReference.fsti(46,25-46,26); use=Pulse.Lib.GhostReference.fsti(46,55-47,41)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (Pulse.Lib.GhostReference.ref @u1 @x2))
          (HasType @x4 PulseCore.FractionalPermission.perm))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.GhostReference_interpretation_Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6 @u1 @x2)))
    :qid Pulse.Lib.GhostReference_interpretation_Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6))
  :named Pulse.Lib.GhostReference_interpretation_Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6))
; Constructor distinct
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(35,4-35,8); use=Pulse.Class.PtsTo.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 171 (Term_constr_id (Pulse.Class.PtsTo.Frac @u0 @x1 @x2 @x3)))
    :pattern ((Pulse.Class.PtsTo.Frac @u0 @x1 @x2 @x3))
    :qid constructor_distinct_Pulse.Class.PtsTo.Frac))
  :named constructor_distinct_Pulse.Class.PtsTo.Frac))
; Constructor distinct
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 110 (Term_constr_id (Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4)))
    :pattern ((Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_Pulse.Class.PtsTo.Mkhas_pts_to))
  :named constructor_distinct_Pulse.Class.PtsTo.Mkhas_pts_to))
; Constructor distinct
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(34,5-34,9); use=Pulse.Class.PtsTo.fst(34,5-34,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 164 (Term_constr_id (Pulse.Class.PtsTo.frac @u0 @x1)))
    :pattern ((Pulse.Class.PtsTo.frac @u0 @x1))
    :qid constructor_distinct_Pulse.Class.PtsTo.frac))
  :named constructor_distinct_Pulse.Class.PtsTo.frac))
; Constructor distinct
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 101 (Term_constr_id (Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 @x3)))
    :pattern ((Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 @x3))
    :qid constructor_distinct_Pulse.Class.PtsTo.has_pts_to))
  :named constructor_distinct_Pulse.Class.PtsTo.has_pts_to))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(35,4-35,8); use=Pulse.Class.PtsTo.fst(35,4-35,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Class.PtsTo.Frac @u1 @x2 @x3 @x4)
      (Pulse.Class.PtsTo.frac @u1 @x5))
     (and
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 PulseCore.FractionalPermission.perm)
      (HasTypeFuel @u0 @x4 @x5)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Class.PtsTo.Frac @u1 @x2 @x3 @x4)
       (Pulse.Class.PtsTo.frac @u1 @x5)))
    :qid data_elim_Pulse.Class.PtsTo.Frac))
  :named data_elim_Pulse.Class.PtsTo.Frac))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Class.PtsTo.Mkhas_pts_to @u1 @u2 @x3 @x4 @x5)
      (Pulse.Class.PtsTo.has_pts_to @u1 @u2 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 (Tm_arrow_c96d1222240cb642cd6be6c3fe727663 @x6 @x7 @u1 @u2))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Class.PtsTo.Mkhas_pts_to @u1 @u2 @x3 @x4 @x5)
       (Pulse.Class.PtsTo.has_pts_to @u1 @u2 @x6 @x7)))
    :qid data_elim_Pulse.Class.PtsTo.Mkhas_pts_to))
  :named data_elim_Pulse.Class.PtsTo.Mkhas_pts_to))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(35,4-35,8); use=Pulse.Class.PtsTo.fst(35,4-35,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 PulseCore.FractionalPermission.perm)
      (HasTypeFuel @u0 @x4 @x2))
     (HasTypeFuel @u0 (Pulse.Class.PtsTo.Frac @u1 @x2 @x3 @x4) (Pulse.Class.PtsTo.frac @u1 @x2)))
    :pattern
     ((HasTypeFuel @u0 (Pulse.Class.PtsTo.Frac @u1 @x2 @x3 @x4) (Pulse.Class.PtsTo.frac @u1 @x2)))
    :qid data_typing_intro_Pulse.Class.PtsTo.Frac@tok))
  :named data_typing_intro_Pulse.Class.PtsTo.Frac@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 (Tm_arrow_c96d1222240cb642cd6be6c3fe727663 @x3 @x4 @u1 @u2)))
     (HasTypeFuel
      @u0
      (Pulse.Class.PtsTo.Mkhas_pts_to @u1 @u2 @x3 @x4 @x5)
      (Pulse.Class.PtsTo.has_pts_to @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.Class.PtsTo.Mkhas_pts_to @u1 @u2 @x3 @x4 @x5)
       (Pulse.Class.PtsTo.has_pts_to @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_Pulse.Class.PtsTo.Mkhas_pts_to@tok))
  :named data_typing_intro_Pulse.Class.PtsTo.Mkhas_pts_to@tok))
; Equation for Pulse.Class.PtsTo.op_Bar_Subtraction_Greater
;;; Fact-ids: Name Pulse.Class.PtsTo.op_Bar_Subtraction_Greater; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(21,6-21,9); use=Pulse.Class.PtsTo.fst(21,6-21,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (Pulse.Class.PtsTo.op_Bar_Subtraction_Greater @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (Pulse.Class.PtsTo.pts_to@tok @u0 @u1) @x2) @x3) @x4) @x5)
       (BoxReal 1.0))
      @x6))
    :pattern ((Pulse.Class.PtsTo.op_Bar_Subtraction_Greater @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_Pulse.Class.PtsTo.op_Bar_Subtraction_Greater))
  :named equation_Pulse.Class.PtsTo.op_Bar_Subtraction_Greater))
; Equation for Pulse.Class.PtsTo.pts_to
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(16,2-16,8); use=Pulse.Class.PtsTo.fst(16,2-16,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (=
     (Pulse.Class.PtsTo.pts_to @u0 @u1 @x2)
     (Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0 @u1 @u0 @x2))
    :pattern ((Pulse.Class.PtsTo.pts_to @u0 @u1 @x2))
    :qid equation_Pulse.Class.PtsTo.pts_to))
  :named equation_Pulse.Class.PtsTo.pts_to))
; Equation for Pulse.Class.PtsTo.pts_to_erased
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_erased; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(29,9-29,22); use=Pulse.Class.PtsTo.fst(29,9-29,22)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Class.PtsTo.pts_to_erased @u0 @u1 @x2 @x3 @x4)
     (Pulse.Class.PtsTo.Mkhas_pts_to
      @u0
      @u1
      @x2
      (FStar.Ghost.erased @u1 @x3)
      (Tm_abs_8c1818fddad5ac6399541e02b038c495 @x2 @u1 @x3 @u0 @x4)))
    :pattern ((Pulse.Class.PtsTo.pts_to_erased @u0 @u1 @x2 @x3 @x4))
    :qid equation_Pulse.Class.PtsTo.pts_to_erased))
  :named equation_Pulse.Class.PtsTo.pts_to_erased))
; Equation for Pulse.Class.PtsTo.pts_to_frac
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(38,9-38,20); use=Pulse.Class.PtsTo.fst(38,9-38,20)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Class.PtsTo.pts_to_frac @u0 @u1 @x2 @x3 @x4)
     (Pulse.Class.PtsTo.Mkhas_pts_to
      @u0
      @u1
      @x2
      (Pulse.Class.PtsTo.frac @u1 @x3)
      (Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46 @x2 @u1 @x3 @u0 @x4)))
    :pattern ((Pulse.Class.PtsTo.pts_to_frac @u0 @u1 @x2 @x3 @x4))
    :qid equation_Pulse.Class.PtsTo.pts_to_frac))
  :named equation_Pulse.Class.PtsTo.pts_to_frac))
; Equation for Pulse.Lib.GhostReference.has_pts_to_ref
;;; Fact-ids: Name Pulse.Lib.GhostReference.has_pts_to_ref; Namespace Pulse.Lib.GhostReference
(assert
 (! ;; def=Pulse.Lib.GhostReference.fsti(46,9-46,23); use=Pulse.Lib.GhostReference.fsti(46,9-46,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.GhostReference.has_pts_to_ref @u0 @x1)
     (Pulse.Class.PtsTo.Mkhas_pts_to
      U_zero
      @u0
      (Pulse.Lib.GhostReference.ref @u0 @x1)
      @x1
      (Tm_abs_7149018e87410ba489cccc83b2d3ee99 @u0 @x1)))
    :pattern ((Pulse.Lib.GhostReference.has_pts_to_ref @u0 @x1))
    :qid equation_Pulse.Lib.GhostReference.has_pts_to_ref))
  :named equation_Pulse.Lib.GhostReference.has_pts_to_ref))
; fresh token
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! (forall ((@u0 Universe))
   (! (= 165 (Term_constr_id (Pulse.Class.PtsTo.frac@tok @u0)))
    :pattern ((Pulse.Class.PtsTo.frac@tok @u0))
    :qid fresh_token_Pulse.Class.PtsTo.frac@tok))
  :named fresh_token_Pulse.Class.PtsTo.frac@tok))
; fresh token
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 102 (Term_constr_id (Pulse.Class.PtsTo.has_pts_to@tok @u0 @u1)))
    :pattern ((Pulse.Class.PtsTo.has_pts_to@tok @u0 @u1))
    :qid fresh_token_Pulse.Class.PtsTo.has_pts_to@tok))
  :named fresh_token_Pulse.Class.PtsTo.has_pts_to@tok))
; inversion axiom
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(34,5-34,9); use=Pulse.Class.PtsTo.fst(34,5-34,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Pulse.Class.PtsTo.frac @u2 @x3))
     (and
      (is-Pulse.Class.PtsTo.Frac @x1)
      (= @u2 (Pulse.Class.PtsTo.Frac_@0 @x1))
      (= @x3 (Pulse.Class.PtsTo.Frac_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Pulse.Class.PtsTo.frac @u2 @x3)))
    :qid fuel_guarded_inversion_Pulse.Class.PtsTo.frac))
  :named fuel_guarded_inversion_Pulse.Class.PtsTo.frac))
; inversion axiom
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Pulse.Class.PtsTo.has_pts_to @u2 @u3 @x4 @x5))
     (and
      (is-Pulse.Class.PtsTo.Mkhas_pts_to @x1)
      (= @u2 (Pulse.Class.PtsTo.Mkhas_pts_to_@0 @x1))
      (= @u3 (Pulse.Class.PtsTo.Mkhas_pts_to_@1 @x1))
      (= @x4 (Pulse.Class.PtsTo.Mkhas_pts_to_@p @x1))
      (= @x5 (Pulse.Class.PtsTo.Mkhas_pts_to_@r @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Pulse.Class.PtsTo.has_pts_to @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_Pulse.Class.PtsTo.has_pts_to))
  :named fuel_guarded_inversion_Pulse.Class.PtsTo.has_pts_to))
; function token typing
;;; Fact-ids: Name Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(16,2-16,8); use=Pulse.Class.PtsTo.fst(16,2-16,8)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to@tok @u0 @u1)
     (Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0 @u0 @u1))
    :pattern ((Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to@tok @u0 @u1))
    :qid function_token_typing_Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to))
  :named function_token_typing_Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to))
; function token typing
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(16,2-16,8); use=Pulse.Class.PtsTo.fst(16,2-16,8)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Pulse.Class.PtsTo.pts_to@tok @u0 @u1)
     (Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3 @u0 @u1))
    :pattern ((Pulse.Class.PtsTo.pts_to@tok @u0 @u1))
    :qid function_token_typing_Pulse.Class.PtsTo.pts_to))
  :named function_token_typing_Pulse.Class.PtsTo.pts_to))
; interpretation_Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,0-17,1); use=Pulse.Class.PtsTo.fst(14,0-17,1)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0 @u2 @u3 @x4) @x0) @x1)
     (Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to @u3 @u2 @x4 @x0 @x1))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0 @u2 @u3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0))
  :named interpretation_Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0))
; interpretation_Tm_abs_7149018e87410ba489cccc83b2d3ee99
;;; Fact-ids: Name Pulse.Lib.GhostReference.has_pts_to_ref; Namespace Pulse.Lib.GhostReference
(assert
 (! ;; def=Pulse.Lib.GhostReference.fsti(47,26-47,39); use=Pulse.Lib.GhostReference.fsti(47,26-47,39)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (Tm_abs_7149018e87410ba489cccc83b2d3ee99 @u3 @x4) @x0) @x1) @x2)
     (Pulse.Lib.GhostReference.pts_to @u3 @x4 @x0 @x1 @x2))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (Tm_abs_7149018e87410ba489cccc83b2d3ee99 @u3 @x4) @x0) @x1) @x2))
    :qid interpretation_Tm_abs_7149018e87410ba489cccc83b2d3ee99))
  :named interpretation_Tm_abs_7149018e87410ba489cccc83b2d3ee99))
; interpretation_Tm_abs_8c1818fddad5ac6399541e02b038c495
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_erased; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(30,26-30,48); use=Pulse.Class.PtsTo.fst(30,26-30,48)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term) (@u6 Universe) (@x7 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_8c1818fddad5ac6399541e02b038c495 @x3 @u4 @x5 @u6 @x7) @x0) @x1)
      @x2)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (Pulse.Class.PtsTo.pts_to@tok @u6 @u4) @x3) @x5) @x7) @x0)
       @x1)
      (FStar.Ghost.reveal @u4 @x5 @x2)))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_8c1818fddad5ac6399541e02b038c495 @x3 @u4 @x5 @u6 @x7) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_8c1818fddad5ac6399541e02b038c495))
  :named interpretation_Tm_abs_8c1818fddad5ac6399541e02b038c495))
; interpretation_Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(39,36-39,59); use=Pulse.Class.PtsTo.fst(39,36-39,59)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term) (@u6 Universe) (@x7 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46 @x3 @u4 @x5 @u6 @x7) @x0) @x1)
      @x2)
     (let ((@lb8 @x2))
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to@tok @u6 @u4) @x3)
           @x5)
          @x7)
         @x0)
        (FStar.Real.op_Star_Dot @x1 (Pulse.Class.PtsTo.Frac_@f @lb8)))
       (Pulse.Class.PtsTo.Frac_@_1 @lb8))))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46 @x3 @u4 @x5 @u6 @x7) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46))
  :named interpretation_Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46))
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! (and
   ;; def=Pulse.Class.PtsTo.fst(34,5-34,9); use=Pulse.Class.PtsTo.fst(34,5-34,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (Pulse.Class.PtsTo.frac@tok @u0))
     :pattern ((Pulse.Class.PtsTo.frac@tok @u0))
     :qid kinding_Pulse.Class.PtsTo.frac@tok))
   ;; def=Pulse.Class.PtsTo.fst(34,5-34,9); use=Pulse.Class.PtsTo.fst(34,5-34,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (Pulse.Class.PtsTo.frac @u0 @x1) (Tm_type @u0)))
     :pattern ((Pulse.Class.PtsTo.frac @u0 @x1))
     :qid kinding_Pulse.Class.PtsTo.frac@tok.1)))
  :named kinding_Pulse.Class.PtsTo.frac@tok))
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! (and
   ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (Pulse.Class.PtsTo.has_pts_to@tok @u0 @u1))
     :pattern ((Pulse.Class.PtsTo.has_pts_to@tok @u0 @u1))
     :qid kinding_Pulse.Class.PtsTo.has_pts_to@tok))
   ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (Pulse.Class.PtsTo.has_pts_to@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (Pulse.Class.PtsTo.has_pts_to@tok @u0 @u1) @x2))
     :qid kinding_Pulse.Class.PtsTo.has_pts_to@tok.1))
   ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType
       (Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 @x3)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1) @u0))))
     :pattern ((Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 @x3))
     :qid kinding_Pulse.Class.PtsTo.has_pts_to@tok.2)))
  :named kinding_Pulse.Class.PtsTo.has_pts_to@tok))
; kinding_Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8 @u0 @u1 @x2 @x3)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u0) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8 @u0 @u1 @x2 @x3)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u0) @u1))))
    :qid kinding_Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8))
  :named kinding_Tm_arrow_0672b491e50bc0ee1b706c89c5eb8ca8))
; kinding_Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3 @u0 @u1)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ @u0)) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3 @u0 @u1)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ @u0)) (U_succ @u1)))))
    :qid kinding_Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3))
  :named kinding_Tm_arrow_41afd1b81662b59f23ebdcebe9d255c3))
; kinding_Tm_arrow_52192ccf60b005b8beaea0609420ebda
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,18-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (Tm_arrow_52192ccf60b005b8beaea0609420ebda @x0 @x1 @u2 @u3)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u3) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_52192ccf60b005b8beaea0609420ebda @x0 @x1 @u2 @u3)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u3) @u2))))
    :qid kinding_Tm_arrow_52192ccf60b005b8beaea0609420ebda))
  :named kinding_Tm_arrow_52192ccf60b005b8beaea0609420ebda))
; kinding_Tm_arrow_68c5247a85ffe06dab8dc698579262a7
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(16,39-38,23); use=Pulse.Class.PtsTo.fst(38,50-39,61)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType
     (Tm_arrow_68c5247a85ffe06dab8dc698579262a7 @x0 @u1 @x2 @u3)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u3) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_68c5247a85ffe06dab8dc698579262a7 @x0 @u1 @x2 @u3)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u3) @u1))))
    :qid kinding_Tm_arrow_68c5247a85ffe06dab8dc698579262a7))
  :named kinding_Tm_arrow_68c5247a85ffe06dab8dc698579262a7))
; kinding_Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6
;;; Fact-ids: Name Pulse.Lib.GhostReference.has_pts_to_ref; Namespace Pulse.Lib.GhostReference
(assert
 (! ;; def=Pulse.Lib.GhostReference.fsti(46,25-46,26); use=Pulse.Lib.GhostReference.fsti(46,55-47,41)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6 @u0 @x1)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6 @u0 @x1)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u0))))
    :qid kinding_Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6))
  :named kinding_Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6))
; kinding_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13
;;; Fact-ids: Name Pulse.Lib.Core.op_exists_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(95,18-95,40); use=Pulse.Lib.Core.fsti(95,29-95,40)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1))))
    :qid kinding_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13))
  :named kinding_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13))
; kinding_Tm_arrow_9951c26a48dd045e26a4fece2070cb89
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_arrow_9951c26a48dd045e26a4fece2070cb89 @u0 @u1 @x2)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_9951c26a48dd045e26a4fece2070cb89 @u0 @u1 @x2)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_9951c26a48dd045e26a4fece2070cb89))
  :named kinding_Tm_arrow_9951c26a48dd045e26a4fece2070cb89))
; kinding_Tm_arrow_c41dce418778d7fc66e83f72373dc1fd
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,18-16,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_arrow_c41dce418778d7fc66e83f72373dc1fd @u0 @u1 @x2)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_c41dce418778d7fc66e83f72373dc1fd @u0 @u1 @x2)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_c41dce418778d7fc66e83f72373dc1fd))
  :named kinding_Tm_arrow_c41dce418778d7fc66e83f72373dc1fd))
; kinding_Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0
;;; Fact-ids: Name Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-16,59); use=Pulse.Class.PtsTo.fst(14,6-16,59)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0 @u0 @u1)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ @u1)) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0 @u0 @u1)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ @u1)) (U_succ @u0)))))
    :qid kinding_Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0))
  :named kinding_Tm_arrow_c6e4cf6a07119ff72bd93582ff210ca0))
; kinding_Tm_arrow_c96d1222240cb642cd6be6c3fe727663
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,18-16,59); use=Pulse.Class.PtsTo.fst(16,11-16,59)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (Tm_arrow_c96d1222240cb642cd6be6c3fe727663 @x0 @x1 @u2 @u3)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u3) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_c96d1222240cb642cd6be6c3fe727663 @x0 @x1 @u2 @u3)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u3) @u2))))
    :qid kinding_Tm_arrow_c96d1222240cb642cd6be6c3fe727663))
  :named kinding_Tm_arrow_c96d1222240cb642cd6be6c3fe727663))
; kinding_Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_erased; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=FStar.Ghost.fsti(53,28-53,36); use=Pulse.Class.PtsTo.fst(29,70-30,50)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType
     (Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b @x0 @u1 @x2 @u3)
     (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u3) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b @x0 @u1 @x2 @u3)
       (Tm_type (U_max (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u3) @u1))))
    :qid kinding_Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b))
  :named kinding_Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b))
; kinding_Tm_arrow_e725f15dd8917c70926d02c810bc8038
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,20-16,59); use=Pulse.Class.PtsTo.fst(14,20-16,8)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_arrow_e725f15dd8917c70926d02c810bc8038 @x0 @u1)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_e725f15dd8917c70926d02c810bc8038 @x0 @u1)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1))))
    :qid kinding_Tm_arrow_e725f15dd8917c70926d02c810bc8038))
  :named kinding_Tm_arrow_e725f15dd8917c70926d02c810bc8038))
; Lemma: Pulse.Lib.GhostReference.pts_to_timeless
;;; Fact-ids: Name Pulse.Lib.GhostReference.pts_to_timeless; Namespace Pulse.Lib.GhostReference
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.GhostReference.ref @u0 @x1))
      (HasType @x3 PulseCore.FractionalPermission.perm)
      (HasType @x4 @x1))
     ;; def=Pulse.Lib.GhostReference.fsti(54,10-54,36); use=Pulse.Lib.GhostReference.fst(33,4-33,19)
     (Valid
      ;; def=Pulse.Lib.GhostReference.fsti(54,10-54,36); use=Pulse.Lib.GhostReference.fst(33,4-33,19)
      (Pulse.Lib.Core.timeless (Pulse.Lib.GhostReference.pts_to @u0 @x1 @x2 @x3 @x4))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.GhostReference.pts_to @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_Pulse.Lib.GhostReference.pts_to_timeless))
  :named lemma_Pulse.Lib.GhostReference.pts_to_timeless))
;;; Fact-ids: Name FStar.Real.op_Star_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(38,6-38,8); use=FStar.Real.fsti(38,6-38,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Real.op_Star_Dot @x0 @x1) (BoxReal (* (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1))))
    :pattern ((FStar.Real.op_Star_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Star_Dot))
  :named primitive_FStar.Real.op_Star_Dot))
; Projector equation
;;; Fact-ids: Name Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(16,2-16,8); use=Pulse.Class.PtsTo.fst(16,2-16,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to @u0 @u1 @x2 @x3 @x4)
     (Pulse.Class.PtsTo.Mkhas_pts_to_@pts_to @x4))
    :pattern ((Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_Pulse.Class.PtsTo.Mkhas_pts_to_@pts_to))
  :named proj_equation_Pulse.Class.PtsTo.Mkhas_pts_to_@pts_to))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(35,4-35,8); use=Pulse.Class.PtsTo.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Class.PtsTo.Frac_@0 (Pulse.Class.PtsTo.Frac @u0 @x1 @x2 @x3)) @u0)
    :pattern ((Pulse.Class.PtsTo.Frac @u0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Class.PtsTo.Frac_@0))
  :named projection_inverse_Pulse.Class.PtsTo.Frac_@0))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(35,4-35,8); use=Pulse.Class.PtsTo.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Class.PtsTo.Frac_@_1 (Pulse.Class.PtsTo.Frac @u0 @x1 @x2 @x3)) @x3)
    :pattern ((Pulse.Class.PtsTo.Frac @u0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Class.PtsTo.Frac_@_1))
  :named projection_inverse_Pulse.Class.PtsTo.Frac_@_1))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(35,4-35,8); use=Pulse.Class.PtsTo.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Class.PtsTo.Frac_@a (Pulse.Class.PtsTo.Frac @u0 @x1 @x2 @x3)) @x1)
    :pattern ((Pulse.Class.PtsTo.Frac @u0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Class.PtsTo.Frac_@a))
  :named projection_inverse_Pulse.Class.PtsTo.Frac_@a))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(35,4-35,8); use=Pulse.Class.PtsTo.fst(35,4-35,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Class.PtsTo.Frac_@f (Pulse.Class.PtsTo.Frac @u0 @x1 @x2 @x3)) @x2)
    :pattern ((Pulse.Class.PtsTo.Frac @u0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Class.PtsTo.Frac_@f))
  :named projection_inverse_Pulse.Class.PtsTo.Frac_@f))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Class.PtsTo.Mkhas_pts_to_@0 (Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
     @u0)
    :pattern ((Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Class.PtsTo.Mkhas_pts_to_@0))
  :named projection_inverse_Pulse.Class.PtsTo.Mkhas_pts_to_@0))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Class.PtsTo.Mkhas_pts_to_@1 (Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
     @u1)
    :pattern ((Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Class.PtsTo.Mkhas_pts_to_@1))
  :named projection_inverse_Pulse.Class.PtsTo.Mkhas_pts_to_@1))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Class.PtsTo.Mkhas_pts_to_@p (Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
     @x2)
    :pattern ((Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Class.PtsTo.Mkhas_pts_to_@p))
  :named projection_inverse_Pulse.Class.PtsTo.Mkhas_pts_to_@p))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Class.PtsTo.Mkhas_pts_to_@pts_to (Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
     @x4)
    :pattern ((Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Class.PtsTo.Mkhas_pts_to_@pts_to))
  :named projection_inverse_Pulse.Class.PtsTo.Mkhas_pts_to_@pts_to))
; Projection inverse
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Class.PtsTo.Mkhas_pts_to_@r (Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
     @x3)
    :pattern ((Pulse.Class.PtsTo.Mkhas_pts_to @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Class.PtsTo.Mkhas_pts_to_@r))
  :named projection_inverse_Pulse.Class.PtsTo.Mkhas_pts_to_@r))
; subterm ordering
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(35,4-35,8); use=Pulse.Class.PtsTo.fst(35,4-35,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Class.PtsTo.Frac @u1 @x2 @x3 @x4)
      (Pulse.Class.PtsTo.frac @u1 @x5))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Class.PtsTo.Frac @u1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (Pulse.Class.PtsTo.Frac @u1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Class.PtsTo.Frac @u1 @x2 @x3 @x4)
       (Pulse.Class.PtsTo.frac @u1 @x5)))
    :qid subterm_ordering_Pulse.Class.PtsTo.Frac))
  :named subterm_ordering_Pulse.Class.PtsTo.Frac))
; subterm ordering
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Class.PtsTo.Mkhas_pts_to @u1 @u2 @x3 @x4 @x5)
      (Pulse.Class.PtsTo.has_pts_to @u1 @u2 @x6 @x7))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x5
       (Pulse.Class.PtsTo.Mkhas_pts_to @u1 @u2 @x3 @x4 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Class.PtsTo.Mkhas_pts_to @u1 @u2 @x3 @x4 @x5)
       (Pulse.Class.PtsTo.has_pts_to @u1 @u2 @x6 @x7)))
    :qid subterm_ordering_Pulse.Class.PtsTo.Mkhas_pts_to))
  :named subterm_ordering_Pulse.Class.PtsTo.Mkhas_pts_to))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(16,2-16,8); use=Pulse.Class.PtsTo.fst(16,2-16,8)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=Pulse.Class.PtsTo.fst(16,2-16,8); use=Pulse.Class.PtsTo.fst(16,2-16,8)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to@tok @u0 @u1) @x2)
         @x3)
        @x4)
       (Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to @u0 @u1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to@tok @u0 @u1) @x2)
          @x3)
         @x4))
      :pattern ((Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to @u0 @u1 @x2 @x3 @x4))
      :qid token_correspondence_Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to.1))
    :pattern ((Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to@tok @u0 @u1))
    :qid token_correspondence_Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to))
  :named token_correspondence_Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to))
; name-token correspondence
;;; Fact-ids: Name Pulse.Class.PtsTo.frac; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(34,5-34,9); use=Pulse.Class.PtsTo.fst(34,5-34,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (Pulse.Class.PtsTo.frac@tok @u0) @x1) (Pulse.Class.PtsTo.frac @u0 @x1))
    :pattern ((ApplyTT (Pulse.Class.PtsTo.frac@tok @u0) @x1))
    :pattern ((Pulse.Class.PtsTo.frac @u0 @x1))
    :qid token_correspondence_Pulse.Class.PtsTo.frac@tok))
  :named token_correspondence_Pulse.Class.PtsTo.frac@tok))
; name-token correspondence
;;; Fact-ids: Name Pulse.Class.PtsTo.has_pts_to; Namespace Pulse.Class.PtsTo; Name Pulse.Class.PtsTo.Mkhas_pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,6-14,16); use=Pulse.Class.PtsTo.fst(14,6-14,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (Pulse.Class.PtsTo.has_pts_to@tok @u0 @u1) @x2) @x3)
     (Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (Pulse.Class.PtsTo.has_pts_to@tok @u0 @u1) @x2) @x3))
    :pattern ((Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 @x3))
    :qid token_correspondence_Pulse.Class.PtsTo.has_pts_to@tok))
  :named token_correspondence_Pulse.Class.PtsTo.has_pts_to@tok))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(16,2-16,8); use=Pulse.Class.PtsTo.fst(16,2-16,8)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=Pulse.Class.PtsTo.fst(16,2-16,8); use=Pulse.Class.PtsTo.fst(16,2-16,8)
    (forall ((@x2 Term))
     (! (=
       (ApplyTT (Pulse.Class.PtsTo.pts_to@tok @u0 @u1) @x2)
       (Pulse.Class.PtsTo.pts_to @u0 @u1 @x2))
      :pattern ((ApplyTT (Pulse.Class.PtsTo.pts_to@tok @u0 @u1) @x2))
      :pattern ((Pulse.Class.PtsTo.pts_to @u0 @u1 @x2))
      :qid token_correspondence_Pulse.Class.PtsTo.pts_to.1))
    :pattern ((Pulse.Class.PtsTo.pts_to@tok @u0 @u1))
    :qid token_correspondence_Pulse.Class.PtsTo.pts_to))
  :named token_correspondence_Pulse.Class.PtsTo.pts_to))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Star_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(38,6-38,8); use=FStar.Real.fsti(38,6-38,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Star_Dot @x0 @x1) FStar.Real.real))
    :pattern ((FStar.Real.op_Star_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Star_Dot))
  :named typing_FStar.Real.op_Star_Dot))
; free var typing
;;; Fact-ids: Name Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(16,2-16,8); use=Pulse.Class.PtsTo.fst(16,2-16,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 @x3)))
     (HasType
      (Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to @u0 @u1 @x2 @x3 @x4)
      (Tm_arrow_c96d1222240cb642cd6be6c3fe727663 @x2 @x3 @u0 @u1)))
    :pattern ((Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to @u0 @u1 @x2 @x3 @x4))
    :qid typing_Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to))
  :named typing_Pulse.Class.PtsTo.__proj__Mkhas_pts_to__item__pts_to))
; free var typing
;;; Fact-ids: Name Pulse.Class.PtsTo.op_Bar_Subtraction_Greater; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(21,6-21,9); use=Pulse.Class.PtsTo.fst(21,6-21,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 @x3))
      (HasType @x5 @x2)
      (HasType @x6 @x3))
     (HasType
      (Pulse.Class.PtsTo.op_Bar_Subtraction_Greater @u0 @u1 @x2 @x3 @x4 @x5 @x6)
      Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Class.PtsTo.op_Bar_Subtraction_Greater @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_Pulse.Class.PtsTo.op_Bar_Subtraction_Greater))
  :named typing_Pulse.Class.PtsTo.op_Bar_Subtraction_Greater))
; free var typing
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(16,2-16,8); use=Pulse.Class.PtsTo.fst(16,2-16,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasType @x2 (Tm_type @u0))
     (HasType
      (Pulse.Class.PtsTo.pts_to @u0 @u1 @x2)
      (Tm_arrow_c41dce418778d7fc66e83f72373dc1fd @u1 @u0 @x2)))
    :pattern ((Pulse.Class.PtsTo.pts_to @u0 @u1 @x2))
    :qid typing_Pulse.Class.PtsTo.pts_to))
  :named typing_Pulse.Class.PtsTo.pts_to))
; free var typing
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_erased; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(29,9-29,22); use=Pulse.Class.PtsTo.fst(29,9-29,22)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 @x3)))
     (HasType
      (Pulse.Class.PtsTo.pts_to_erased @u0 @u1 @x2 @x3 @x4)
      (Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 (FStar.Ghost.erased @u1 @x3))))
    :pattern ((Pulse.Class.PtsTo.pts_to_erased @u0 @u1 @x2 @x3 @x4))
    :qid typing_Pulse.Class.PtsTo.pts_to_erased))
  :named typing_Pulse.Class.PtsTo.pts_to_erased))
; free var typing
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(38,9-38,20); use=Pulse.Class.PtsTo.fst(38,9-38,20)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 @x3)))
     (HasType
      (Pulse.Class.PtsTo.pts_to_frac @u0 @u1 @x2 @x3 @x4)
      (Pulse.Class.PtsTo.has_pts_to @u0 @u1 @x2 (Pulse.Class.PtsTo.frac @u1 @x3))))
    :pattern ((Pulse.Class.PtsTo.pts_to_frac @u0 @u1 @x2 @x3 @x4))
    :qid typing_Pulse.Class.PtsTo.pts_to_frac))
  :named typing_Pulse.Class.PtsTo.pts_to_frac))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostReference.has_pts_to_ref; Namespace Pulse.Lib.GhostReference
(assert
 (! ;; def=Pulse.Lib.GhostReference.fsti(46,9-46,23); use=Pulse.Lib.GhostReference.fsti(46,9-46,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType
      (Pulse.Lib.GhostReference.has_pts_to_ref @u0 @x1)
      (Pulse.Class.PtsTo.has_pts_to U_zero @u0 (Pulse.Lib.GhostReference.ref @u0 @x1) @x1)))
    :pattern ((Pulse.Lib.GhostReference.has_pts_to_ref @u0 @x1))
    :qid typing_Pulse.Lib.GhostReference.has_pts_to_ref))
  :named typing_Pulse.Lib.GhostReference.has_pts_to_ref))
; typing_Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(14,0-17,1); use=Pulse.Class.PtsTo.fst(14,0-17,1)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0 @u0 @u1 @x2)
     (Tm_arrow_9951c26a48dd045e26a4fece2070cb89 @u0 @u1 @x2))
    :pattern ((Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0 @u0 @u1 @x2))
    :qid typing_Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0))
  :named typing_Tm_abs_5f59d2b09a2aed9c4d8f682792c5b9a0))
; typing_Tm_abs_7149018e87410ba489cccc83b2d3ee99
;;; Fact-ids: Name Pulse.Lib.GhostReference.has_pts_to_ref; Namespace Pulse.Lib.GhostReference
(assert
 (! ;; def=Pulse.Lib.GhostReference.fsti(47,26-47,39); use=Pulse.Lib.GhostReference.fsti(47,26-47,39)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_7149018e87410ba489cccc83b2d3ee99 @u0 @x1)
     (Tm_arrow_7f432af7ca02dc2cc87b1d3019ae54d6 @u0 @x1))
    :pattern ((Tm_abs_7149018e87410ba489cccc83b2d3ee99 @u0 @x1))
    :qid typing_Tm_abs_7149018e87410ba489cccc83b2d3ee99))
  :named typing_Tm_abs_7149018e87410ba489cccc83b2d3ee99))
; typing_Tm_abs_8c1818fddad5ac6399541e02b038c495
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_erased; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(30,26-30,48); use=Pulse.Class.PtsTo.fst(30,26-30,48)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (HasType
     (Tm_abs_8c1818fddad5ac6399541e02b038c495 @x0 @u1 @x2 @u3 @x4)
     (Tm_arrow_e6fcba4ed22e60ee1ee89dd73a6eb66b @x0 @u1 @x2 @u3))
    :pattern ((Tm_abs_8c1818fddad5ac6399541e02b038c495 @x0 @u1 @x2 @u3 @x4))
    :qid typing_Tm_abs_8c1818fddad5ac6399541e02b038c495))
  :named typing_Tm_abs_8c1818fddad5ac6399541e02b038c495))
; typing_Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46
;;; Fact-ids: Name Pulse.Class.PtsTo.pts_to_frac; Namespace Pulse.Class.PtsTo
(assert
 (! ;; def=Pulse.Class.PtsTo.fst(39,36-39,59); use=Pulse.Class.PtsTo.fst(39,36-39,59)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (HasType
     (Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46 @x0 @u1 @x2 @u3 @x4)
     (Tm_arrow_68c5247a85ffe06dab8dc698579262a7 @x0 @u1 @x2 @u3))
    :pattern ((Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46 @x0 @u1 @x2 @u3 @x4))
    :qid typing_Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46))
  :named typing_Tm_abs_c7d59fef88f8b5320e9a5cfba1726f46))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (r: Pulse.Lib.GhostReference.ref a).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (v: FStar.Ghost.erased a).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       forall (p: PulseCore.FractionalPermission.perm) (x: Prims.unit).
;         (* - Could not prove post-condition *)
;         p /. 2.0R >. 0.0R /\
;         (forall (return_val: PulseCore.FractionalPermission.perm).
;             return_val == p /. 2.0R ==>
;             (forall (any_result: Pulse.Class.PtsTo.frac (FStar.Ghost.erased a)).
;                 Pulse.Class.PtsTo.Frac (p /. 2.0R) v == any_result ==>
;                 (forall (any_result: Pulse.Lib.Core.slprop).
;                     r |-> Pulse.Class.PtsTo.Frac (p /. 2.0R) v == any_result ==> p /. 2.0R >. 0.0R))
;         )
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.GhostReference.share’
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
   ;; def=Pulse.Lib.GhostReference.fsti(89,0-93,37); use=Pulse.Lib.GhostReference.fsti(89,0-93,37)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type a))
      ;; def=Pulse.Lib.GhostReference.fsti(90,17-93,17); use=Pulse.Lib.GhostReference.fsti(90,17-93,17)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
         ;; def=Pulse.Lib.GhostReference.fsti(90,30-93,17); use=Pulse.Lib.GhostReference.fsti(90,30-93,17)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 (FStar.Ghost.erased a @x0))
            ;; def=Pulse.Lib.GhostReference.fsti(90,41-93,17); use=Pulse.Lib.GhostReference.fsti(90,41-93,17)
            (forall ((@x3 Term) (@x4 Term))
             (! (implies
               (and (HasType @x3 PulseCore.FractionalPermission.perm) (HasType @x4 Prims.unit))
               ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostReference.fsti(92,14-93,17)
               (and
                ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.GhostReference.fsti(92,26-92,28)
                (or
                 label_1
                 ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.GhostReference.fsti(92,26-92,28)
                 (Valid
                  ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.GhostReference.fsti(92,26-92,28)
                  (FStar.Real.op_Greater_Dot
                   (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0))
                   (BoxReal 0.0))))
                ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.GhostReference.fsti(92,14-93,17)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 PulseCore.FractionalPermission.perm)
                    ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.GhostReference.fsti(92,14-93,17)
                    (= @x5 (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0))))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostReference.fsti(92,14-93,17)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 (Pulse.Class.PtsTo.frac a (FStar.Ghost.erased a @x0)))
                       ;; def=Pulse.Class.PtsTo.fst(21,41-21,42); use=Pulse.Lib.GhostReference.fsti(92,14-93,17)
                       (=
                        (Pulse.Class.PtsTo.Frac
                         a
                         (FStar.Ghost.erased a @x0)
                         (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0))
                         @x2)
                        @x6))
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostReference.fsti(92,14-93,17)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 Pulse.Lib.Core.slprop)
                          ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.Lib.GhostReference.fsti(92,14-93,17)
                          (=
                           (Pulse.Class.PtsTo.op_Bar_Subtraction_Greater
                            U_zero
                            a
                            (Pulse.Lib.GhostReference.ref a @x0)
                            (Pulse.Class.PtsTo.frac a (FStar.Ghost.erased a @x0))
                            (Pulse.Class.PtsTo.pts_to_frac
                             U_zero
                             a
                             (Pulse.Lib.GhostReference.ref a @x0)
                             (FStar.Ghost.erased a @x0)
                             (Pulse.Class.PtsTo.pts_to_erased
                              U_zero
                              a
                              (Pulse.Lib.GhostReference.ref a @x0)
                              @x0
                              (Pulse.Lib.GhostReference.has_pts_to_ref a @x0)))
                            @x1
                            (Pulse.Class.PtsTo.Frac
                             a
                             (FStar.Ghost.erased a @x0)
                             (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0))
                             @x2))
                           @x7))
                         ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.GhostReference.fsti(93,26-93,28)
                         (or
                          label_2
                          ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.GhostReference.fsti(92,14-93,17)
                          (Valid
                           ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.GhostReference.fsti(92,14-93,17)
                           (FStar.Real.op_Greater_Dot
                            (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0))
                            (BoxReal 0.0)))))
                        :qid @query.6)))
                     :qid @query.5)))
                  :qid @query.4))))
              :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.GhostReference.share, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (v: FStar.Ghost.erased a)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.unit).
;   p /. 2.0R >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(103,14-104,17): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.GhostReference.fst(106,2-109,33): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.share] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x2 (FStar.Ghost.erased a @x0))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0)) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.GhostReference.share, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (v: FStar.Ghost.erased a)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p)).
;   p /. 2.0R >. 0.0R /\
;   FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac
;     (FStar.Pervasives.Native.Some (v, p /. 2.0R))
;     (FStar.Pervasives.Native.Some (v, p /. 2.0R))
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(107,2-107,10): core_check_term_at_type
; @Pulse.Lib.GhostReference.fst(107,2-107,70): st
; @Pulse.Lib.GhostReference.fst(107,2-107,70): Tm_ST
; @Pulse.Lib.GhostReference.fst(107,2-109,33): check_bind
; @Pulse.Lib.GhostReference.fst(107,2-109,33): Tm_Bind
; @Pulse.Lib.GhostReference.fst(107,2-109,33): check_bind
; @Pulse.Lib.GhostReference.fst(107,2-109,33): Tm_Bind
; @Pulse.Lib.GhostReference.fst(106,2-106,22): check_assert
; @Pulse.Lib.GhostReference.fst(106,2-106,22): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(106,2-109,33): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.share] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x2 (FStar.Ghost.erased a @x0))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x3))))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.GhostReference.fst(107,5-107,10)
      (and
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (or
        label_1
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (Valid
         ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
         (FStar.Real.op_Greater_Dot (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0)) (BoxReal 0.0))))
       ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.GhostReference.fst(107,5-107,10)
       (or
        label_2
        ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.GhostReference.fst(107,5-107,10)
        (Valid
         ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.GhostReference.fst(107,5-107,10)
         (FStar.PCM.composable
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x2)
            (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0))))
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x2)
            (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0)))))))))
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

; QUERY ID: (Pulse.Lib.GhostReference.share, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (v: FStar.Ghost.erased a)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p)).
;   Pulse.Lib.GhostPCMReference.pts_to r (FStar.Pervasives.Native.Some (v, p)) ==
;   Pulse.Lib.GhostPCMReference.pts_to r
;     (FStar.PCM.op Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (v, p /. 2.0R))
;         (FStar.Pervasives.Native.Some (v, p /. 2.0R)))
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.share] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x2 (FStar.Ghost.erased a @x0))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x3))))
      ;; def=Pulse.Lib.GhostReference.fst(101,34-107,68); use=Pulse.Lib.GhostReference.fst(25,33-107,60)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(101,34-107,68); use=Pulse.Lib.GhostReference.fst(25,33-107,60)
       (=
        (Pulse.Lib.GhostPCMReference.pts_to
         a
         (Pulse.Lib.PCM.Fraction.fractional a @x0)
         (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
         @x1
         (FStar.Pervasives.Native.Some
          a
          (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
          (FStar.Pervasives.Native.Mktuple2
           a
           U_zero
           @x0
           PulseCore.FractionalPermission.perm
           (FStar.Ghost.reveal a @x0 @x2)
           @x3)))
        (Pulse.Lib.GhostPCMReference.pts_to
         a
         (Pulse.Lib.PCM.Fraction.fractional a @x0)
         (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
         @x1
         (FStar.PCM.op
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x2)
            (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0))))
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x2)
            (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0)))))))))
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

; QUERY ID: (Pulse.Lib.GhostReference.share, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (v: FStar.Ghost.erased a)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p))
;   (__: Prims.unit).
;   Pulse.Lib.PCM.Fraction.perm_ok (p /. 2.0R)
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(109,2-109,32): check_assert
; @Pulse.Lib.GhostReference.fst(109,2-109,32): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(108,2-108,32): check_assert
; @Pulse.Lib.GhostReference.fst(108,2-108,32): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(107,2-109,33): check_bind
; @Pulse.Lib.GhostReference.fst(107,2-109,33): Tm_Bind
; @Pulse.Lib.GhostReference.fst(107,2-109,33): check_bind
; @Pulse.Lib.GhostReference.fst(107,2-109,33): Tm_Bind
; @Pulse.Lib.GhostReference.fst(106,2-106,22): check_assert
; @Pulse.Lib.GhostReference.fst(106,2-106,22): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(106,2-109,33): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.share] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x2 (FStar.Ghost.erased a @x0))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x3)))
       (HasType @x5 Prims.unit))
      ;; def=Pulse.Lib.GhostReference.fst(109,19-109,28); use=Pulse.Lib.GhostReference.fst(30,37-109,28)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(109,19-109,28); use=Pulse.Lib.GhostReference.fst(30,37-109,28)
       (Valid
        ;; def=Pulse.Lib.GhostReference.fst(109,19-109,28); use=Pulse.Lib.GhostReference.fst(30,37-109,28)
        (Pulse.Lib.PCM.Fraction.perm_ok (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0))))))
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

; QUERY ID: (Pulse.Lib.GhostReference.share, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (v: FStar.Ghost.erased a)
;   (p: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p))
;   (__: Prims.unit).
;   Pulse.Lib.PCM.Fraction.perm_ok (p /. 2.0R)
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(108,2-108,32): check_assert
; @Pulse.Lib.GhostReference.fst(108,2-108,32): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(107,2-109,33): check_bind
; @Pulse.Lib.GhostReference.fst(107,2-109,33): Tm_Bind
; @Pulse.Lib.GhostReference.fst(107,2-109,33): check_bind
; @Pulse.Lib.GhostReference.fst(107,2-109,33): Tm_Bind
; @Pulse.Lib.GhostReference.fst(106,2-106,22): check_assert
; @Pulse.Lib.GhostReference.fst(106,2-106,22): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(106,2-109,33): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.share] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x2 (FStar.Ghost.erased a @x0))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x3)))
       (HasType @x5 Prims.unit))
      ;; def=Pulse.Lib.GhostReference.fst(108,19-108,28); use=Pulse.Lib.GhostReference.fst(30,37-108,28)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(108,19-108,28); use=Pulse.Lib.GhostReference.fst(30,37-108,28)
       (Valid
        ;; def=Pulse.Lib.GhostReference.fst(108,19-108,28); use=Pulse.Lib.GhostReference.fst(30,37-108,28)
        (Pulse.Lib.PCM.Fraction.perm_ok (FStar.Real.op_Slash_Dot @x3 (BoxReal 2.0))))))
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

; QUERY ID: (Pulse.Lib.GhostReference.share, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (x0: FStar.Ghost.erased a)
;   (x1: FStar.Ghost.erased a)
;   (p0: PulseCore.FractionalPermission.perm)
;   (p1: PulseCore.FractionalPermission.perm)
;   (__: Prims.unit).
;   p0 +. p1 >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fsti(100,13-101,25): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.GhostReference.fsti(96,0-101,25): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x2 (FStar.Ghost.erased a @x0))
       (HasType @x3 (FStar.Ghost.erased a @x0))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x4 @x5) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.GhostReference.0, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (r: Pulse.Lib.GhostReference.ref a).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (x0: FStar.Ghost.erased a).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       forall (x1: FStar.Ghost.erased a).
;         (* - Subtyping check failed\n  - Expected type Type got type Type *)
;         forall (p0: PulseCore.FractionalPermission.perm).
;           (* - Subtyping check failed\n  - Expected type Type got type Type *)
;           forall (p1: PulseCore.FractionalPermission.perm) (x: Prims.unit).
;             (* - Could not prove post-condition *) p0 +. p1 >. 0.0R
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.GhostReference.gather’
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
   ;; def=Pulse.Lib.GhostReference.fsti(96,0-101,25); use=Pulse.Lib.GhostReference.fsti(96,0-101,25)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type a))
      ;; def=Pulse.Lib.GhostReference.fsti(97,18-101,25); use=Pulse.Lib.GhostReference.fsti(97,18-101,25)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
         ;; def=Pulse.Lib.GhostReference.fsti(97,31-101,25); use=Pulse.Lib.GhostReference.fsti(97,31-101,25)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 (FStar.Ghost.erased a @x0))
            ;; def=Pulse.Lib.GhostReference.fsti(97,47-101,25); use=Pulse.Lib.GhostReference.fsti(97,47-101,25)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 (FStar.Ghost.erased a @x0))
               ;; def=Pulse.Lib.GhostReference.fsti(97,47-101,25); use=Pulse.Lib.GhostReference.fsti(97,47-101,25)
               (forall ((@x4 Term))
                (! (implies
                  (HasType @x4 PulseCore.FractionalPermission.perm)
                  ;; def=Pulse.Lib.GhostReference.fsti(97,66-101,25); use=Pulse.Lib.GhostReference.fsti(97,66-101,25)
                  (forall ((@x5 Term) (@x6 Term))
                   (! (implies
                     (and (HasType @x5 PulseCore.FractionalPermission.perm) (HasType @x6 Prims.unit))
                     ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.GhostReference.fsti(100,26-100,28)
                     (or
                      label_1
                      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.GhostReference.fsti(100,26-100,28)
                      (Valid
                       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.GhostReference.fsti(100,26-100,28)
                       (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x4 @x5) (BoxReal 0.0)))))
                    :qid @query.5)))
                 :qid @query.4)))
              :qid @query.3)))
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

; QUERY ID: (Pulse.Lib.GhostReference.gather, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (x0: FStar.Ghost.erased a)
;   (x1: FStar.Ghost.erased a)
;   (p0: PulseCore.FractionalPermission.perm)
;   (p1: PulseCore.FractionalPermission.perm)
;   (__: Prims.unit).
;   p0 +. p1 >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(118,13-119,25): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.GhostReference.fst(121,2-124,32): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.gather] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x2 (FStar.Ghost.erased a @x0))
       (HasType @x3 (FStar.Ghost.erased a @x0))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 Prims.unit))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x4 @x5) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.GhostReference.gather, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (x0: FStar.Ghost.erased a)
;   (x1: FStar.Ghost.erased a)
;   (p0: PulseCore.FractionalPermission.perm)
;   (p1: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p0))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p1))
;   (__:
;   Prims.squash (FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (x0, p0))
;         (FStar.Pervasives.Native.Some (x1, p1)))).
;   p0 +. p1 >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(124,8-124,14): core_check_term
; check_slprop_with_core
; @Pulse.Lib.GhostReference.fst(124,2-124,32): check_assert
; @Pulse.Lib.GhostReference.fst(124,2-124,32): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(123,2-124,32): check_bind
; @Pulse.Lib.GhostReference.fst(123,2-124,32): Tm_Bind
; @Pulse.Lib.GhostReference.fst(123,2-124,32): check_bind
; @Pulse.Lib.GhostReference.fst(123,2-124,32): Tm_Bind
; @Pulse.Lib.GhostReference.fst(122,2-122,24): check_assert
; @Pulse.Lib.GhostReference.fst(122,2-122,24): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(121,2-121,24): check_assert
; @Pulse.Lib.GhostReference.fst(121,2-121,24): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(121,2-124,32): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.gather] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x2 (FStar.Ghost.erased a @x0))
       (HasType @x3 (FStar.Ghost.erased a @x0))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x4)))
       (HasType @x7 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x5)))
       (HasType
        @x8
        (Prims.squash
         (FStar.PCM.composable
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x2)
            @x4))
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x3)
            @x5))))))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x4 @x5) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.GhostReference.gather, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (x0: FStar.Ghost.erased a)
;   (x1: FStar.Ghost.erased a)
;   (p0: PulseCore.FractionalPermission.perm)
;   (p1: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p0))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p1))
;   (__:
;   Prims.squash (FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (x0, p0))
;         (FStar.Pervasives.Native.Some (x1, p1)))).
;   x0 == x1
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(124,2-124,32): check_return
; @Pulse.Lib.GhostReference.fst(124,2-124,32): Tm_Return
; @Pulse.Lib.GhostReference.fst(124,2-124,32): check_assert
; @Pulse.Lib.GhostReference.fst(124,2-124,32): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(123,2-124,32): check_bind
; @Pulse.Lib.GhostReference.fst(123,2-124,32): Tm_Bind
; @Pulse.Lib.GhostReference.fst(123,2-124,32): check_bind
; @Pulse.Lib.GhostReference.fst(123,2-124,32): Tm_Bind
; @Pulse.Lib.GhostReference.fst(122,2-122,24): check_assert
; @Pulse.Lib.GhostReference.fst(122,2-122,24): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(121,2-121,24): check_assert
; @Pulse.Lib.GhostReference.fst(121,2-121,24): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(121,2-124,32): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.gather] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x2 (FStar.Ghost.erased a @x0))
       (HasType @x3 (FStar.Ghost.erased a @x0))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x4)))
       (HasType @x7 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x5)))
       (HasType
        @x8
        (Prims.squash
         (FStar.PCM.composable
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x2)
            @x4))
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x3)
            @x5))))))
      ;; def=Pulse.Lib.GhostReference.fst(115,54-119,24); use=Pulse.Lib.GhostReference.fst(115,47-119,24)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(115,54-119,24); use=Pulse.Lib.GhostReference.fst(115,47-119,24)
       (= @x2 @x3)))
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

; QUERY ID: (Pulse.Lib.GhostReference.gather, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_5aa920a17995d0f61a4f940906701385 (Universe Term Term) Term)
; haseq for Tm_refine_5aa920a17995d0f61a4f940906701385
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2))))
    :qid haseqTm_refine_5aa920a17995d0f61a4f940906701385))
  :named haseqTm_refine_5aa920a17995d0f61a4f940906701385))
; refinement_interpretation
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5aa920a17995d0f61a4f940906701385 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
      (= @x3 @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5aa920a17995d0f61a4f940906701385 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_5aa920a17995d0f61a4f940906701385))
  :named refinement_interpretation_Tm_refine_5aa920a17995d0f61a4f940906701385))
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5aa920a17995d0f61a4f940906701385))
  :named refinement_kinding_Tm_refine_5aa920a17995d0f61a4f940906701385))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (r: Pulse.Lib.GhostReference.ref a) (x0: FStar.Ghost.erased a)
;   (x1: FStar.Ghost.erased a) (p0: PulseCore.FractionalPermission.perm)
;   (p1: PulseCore.FractionalPermission.perm) (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p0))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p1))
;   (__:
;   Prims.squash (FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (x0, p0))
;         (FStar.Pervasives.Native.Some (x1, p1)))) (__: Prims.unit) (__: Prims.squash (x0 == x1)).
;   x0 == x1
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(124,2-124,32): check_return
; @Pulse.Lib.GhostReference.fst(124,2-124,32): Tm_Return
; @Pulse.Lib.GhostReference.fst(124,2-124,32): check_assert
; @Pulse.Lib.GhostReference.fst(124,2-124,32): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(123,2-124,32): check_bind
; @Pulse.Lib.GhostReference.fst(123,2-124,32): Tm_Bind
; @Pulse.Lib.GhostReference.fst(123,2-124,32): check_bind
; @Pulse.Lib.GhostReference.fst(123,2-124,32): Tm_Bind
; @Pulse.Lib.GhostReference.fst(122,2-122,24): check_assert
; @Pulse.Lib.GhostReference.fst(122,2-122,24): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(121,2-121,24): check_assert
; @Pulse.Lib.GhostReference.fst(121,2-121,24): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(121,2-124,32): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.gather] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x2 (FStar.Ghost.erased a @x0))
       (HasType @x3 (FStar.Ghost.erased a @x0))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x4)))
       (HasType @x7 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x5)))
       (HasType
        @x8
        (Prims.squash
         (FStar.PCM.composable
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x2)
            @x4))
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x3)
            @x5)))))
       (HasType @x9 Prims.unit)
       (HasType @x10 (Tm_refine_5aa920a17995d0f61a4f940906701385 a @x2 @x3)))
      ;; def=Pulse.Lib.GhostReference.fst(115,54-119,24); use=Pulse.Lib.GhostReference.fst(115,47-119,24)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(115,54-119,24); use=Pulse.Lib.GhostReference.fst(115,47-119,24)
       (= @x2 @x3)))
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

; QUERY ID: (Pulse.Lib.GhostReference.gather, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (x0: FStar.Ghost.erased a)
;   (x1: FStar.Ghost.erased a)
;   (p0: PulseCore.FractionalPermission.perm)
;   (p1: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p0))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p1))
;   (__:
;   Prims.squash (FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (x0, p0))
;         (FStar.Pervasives.Native.Some (x1, p1)))).
;   Pulse.Lib.PCM.Fraction.perm_ok (p0 +. p1)
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(124,2-124,32): check_assert
; @Pulse.Lib.GhostReference.fst(124,2-124,32): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(123,2-124,32): check_bind
; @Pulse.Lib.GhostReference.fst(123,2-124,32): Tm_Bind
; @Pulse.Lib.GhostReference.fst(123,2-124,32): check_bind
; @Pulse.Lib.GhostReference.fst(123,2-124,32): Tm_Bind
; @Pulse.Lib.GhostReference.fst(122,2-122,24): check_assert
; @Pulse.Lib.GhostReference.fst(122,2-122,24): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(121,2-121,24): check_assert
; @Pulse.Lib.GhostReference.fst(121,2-121,24): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(121,2-124,32): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.gather] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x2 (FStar.Ghost.erased a @x0))
       (HasType @x3 (FStar.Ghost.erased a @x0))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x4)))
       (HasType @x7 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x5)))
       (HasType
        @x8
        (Prims.squash
         (FStar.PCM.composable
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x2)
            @x4))
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x3)
            @x5))))))
      ;; def=Pulse.Lib.GhostReference.fst(124,19-124,27); use=Pulse.Lib.GhostReference.fst(30,37-124,27)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(124,19-124,27); use=Pulse.Lib.GhostReference.fst(30,37-124,27)
       (Valid
        ;; def=Pulse.Lib.GhostReference.fst(124,19-124,27); use=Pulse.Lib.GhostReference.fst(30,37-124,27)
        (Pulse.Lib.PCM.Fraction.perm_ok (FStar.Real.op_Plus_Dot @x4 @x5)))))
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

; QUERY ID: (Pulse.Lib.GhostReference.gather, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (x0: FStar.Ghost.erased a)
;   (x1: FStar.Ghost.erased a)
;   (p0: PulseCore.FractionalPermission.perm)
;   (p1: PulseCore.FractionalPermission.perm)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p0))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p1))
;   (__:
;   Prims.squash (FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (x0, p0))
;         (FStar.Pervasives.Native.Some (x1, p1)))).
;   FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac
;     (FStar.Pervasives.Native.Some (x0, p0))
;     (FStar.Pervasives.Native.Some (x1, p1)) /\
;   Pulse.Lib.GhostPCMReference.pts_to r
;     (FStar.PCM.op Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (x0, p0))
;         (FStar.Pervasives.Native.Some (x1, p1))) ==
;   Pulse.Lib.GhostPCMReference.pts_to r (FStar.Pervasives.Native.Some (x0, p0 +. p1))
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.gather] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x2 (FStar.Ghost.erased a @x0))
       (HasType @x3 (FStar.Ghost.erased a @x0))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x4)))
       (HasType @x7 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x5)))
       (HasType
        @x8
        (Prims.squash
         (FStar.PCM.composable
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x2)
            @x4))
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x3)
            @x5))))))
      ;; def=Pulse.Lib.GhostReference.fst(115,35-124,31); use=Pulse.Lib.GhostReference.fst(25,33-124,31)
      (and
       ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostPCMReference.fsti(129,21-129,23)
       (or
        label_1
        ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostPCMReference.fsti(129,21-129,23)
        (Valid
         ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostPCMReference.fsti(129,21-129,23)
         (FStar.PCM.composable
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x2)
            @x4))
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x3)
            @x5)))))
       ;; def=Pulse.Lib.GhostReference.fst(115,35-124,31); use=Pulse.Lib.GhostReference.fst(25,33-124,31)
       (or
        label_2
        ;; def=Pulse.Lib.GhostReference.fst(115,35-124,31); use=Pulse.Lib.GhostReference.fst(25,33-124,31)
        (=
         (Pulse.Lib.GhostPCMReference.pts_to
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          @x1
          (FStar.PCM.op
           a
           (Pulse.Lib.PCM.Fraction.fractional a @x0)
           (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
           (FStar.Pervasives.Native.Some
            a
            (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
            (FStar.Pervasives.Native.Mktuple2
             a
             U_zero
             @x0
             PulseCore.FractionalPermission.perm
             (FStar.Ghost.reveal a @x0 @x2)
             @x4))
           (FStar.Pervasives.Native.Some
            a
            (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
            (FStar.Pervasives.Native.Mktuple2
             a
             U_zero
             @x0
             PulseCore.FractionalPermission.perm
             (FStar.Ghost.reveal a @x0 @x3)
             @x5))))
         (Pulse.Lib.GhostPCMReference.pts_to
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          @x1
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            (FStar.Ghost.reveal a @x0 @x2)
            (FStar.Real.op_Plus_Dot @x4 @x5))))))))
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

; QUERY ID: (Pulse.Lib.GhostReference.gather, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (p: PulseCore.FractionalPermission.perm)
;   (q: PulseCore.FractionalPermission.perm)
;   (v0: a)
;   (v1: a)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok q))
;   (__:
;   Prims.squash (FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (v0, p))
;         (FStar.Pervasives.Native.Some (v1, q)))).
;   FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac
;     (FStar.Pervasives.Native.Some (v0, p))
;     (FStar.Pervasives.Native.Some (v1, q))
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(141,2-141,10): core_check_term_at_type
; @Pulse.Lib.GhostReference.fst(141,2-141,42): st
; @Pulse.Lib.GhostReference.fst(141,2-141,42): Tm_ST
; @Pulse.Lib.GhostReference.fst(141,2-143,22): check_bind
; @Pulse.Lib.GhostReference.fst(141,2-143,22): Tm_Bind
; @Pulse.Lib.GhostReference.fst(141,2-143,22): check_bind
; @Pulse.Lib.GhostReference.fst(141,2-143,22): Tm_Bind
; @Pulse.Lib.GhostReference.fst(140,2-143,22): check_bind
; @Pulse.Lib.GhostReference.fst(140,2-143,22): Tm_Bind
; @Pulse.Lib.GhostReference.fst(140,2-143,22): check_bind
; @Pulse.Lib.GhostReference.fst(140,2-143,22): Tm_Bind
; @Pulse.Lib.GhostReference.fst(139,2-139,23): check_assert
; @Pulse.Lib.GhostReference.fst(139,2-139,23): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(138,2-138,23): check_assert
; @Pulse.Lib.GhostReference.fst(138,2-138,23): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(138,2-143,22): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.pts_to_injective_eq] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x6 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x1)))
       (HasType @x7 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x2)))
       (HasType
        @x8
        (Prims.squash
         (FStar.PCM.composable
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            @x3
            @x1))
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            @x4
            @x2))))))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.GhostReference.fst(141,5-141,10)
      (or
       label_1
       ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.GhostReference.fst(141,5-141,10)
       (Valid
        ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.GhostReference.fst(141,5-141,10)
        (FStar.PCM.composable
         a
         (Pulse.Lib.PCM.Fraction.fractional a @x0)
         (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
         (FStar.Pervasives.Native.Some
          a
          (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
          (FStar.Pervasives.Native.Mktuple2 a U_zero @x0 PulseCore.FractionalPermission.perm @x3 @x1))
         (FStar.Pervasives.Native.Some
          a
          (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
          (FStar.Pervasives.Native.Mktuple2 a U_zero @x0 PulseCore.FractionalPermission.perm @x4 @x2))))))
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

; QUERY ID: (Pulse.Lib.GhostReference.pts_to_injective_eq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (p: PulseCore.FractionalPermission.perm) (q: PulseCore.FractionalPermission.perm)
;   (v0: a) (v1: a) (r: Pulse.Lib.GhostReference.ref a)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok q))
;   (__:
;   Prims.squash (FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (v0, p))
;         (FStar.Pervasives.Native.Some (v1, q)))) (__: Prims.unit).
;   v0 == v1
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(143,2-143,21): check_return
; @Pulse.Lib.GhostReference.fst(143,2-143,21): Tm_Return
; @Pulse.Lib.GhostReference.fst(143,2-143,21): check_assert
; @Pulse.Lib.GhostReference.fst(143,2-143,21): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(142,2-142,21): check_assert
; @Pulse.Lib.GhostReference.fst(142,2-142,21): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(141,2-143,22): check_bind
; @Pulse.Lib.GhostReference.fst(141,2-143,22): Tm_Bind
; @Pulse.Lib.GhostReference.fst(141,2-143,22): check_bind
; @Pulse.Lib.GhostReference.fst(141,2-143,22): Tm_Bind
; @Pulse.Lib.GhostReference.fst(140,2-143,22): check_bind
; @Pulse.Lib.GhostReference.fst(140,2-143,22): Tm_Bind
; @Pulse.Lib.GhostReference.fst(140,2-143,22): check_bind
; @Pulse.Lib.GhostReference.fst(140,2-143,22): Tm_Bind
; @Pulse.Lib.GhostReference.fst(139,2-139,23): check_assert
; @Pulse.Lib.GhostReference.fst(139,2-139,23): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(138,2-138,23): check_assert
; @Pulse.Lib.GhostReference.fst(138,2-138,23): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(138,2-143,22): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.pts_to_injective_eq] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x6 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x1)))
       (HasType @x7 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x2)))
       (HasType
        @x8
        (Prims.squash
         (FStar.PCM.composable
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            @x3
            @x1))
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            @x4
            @x2)))))
       (HasType @x9 Prims.unit))
      ;; def=Pulse.Lib.GhostReference.fst(132,33-136,24); use=Pulse.Lib.GhostReference.fst(132,33-136,24)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(132,33-136,24); use=Pulse.Lib.GhostReference.fst(132,33-136,24)
       (= @x3 @x4)))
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

; QUERY ID: (Pulse.Lib.GhostReference.pts_to_injective_eq, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (p: PulseCore.FractionalPermission.perm) (q: PulseCore.FractionalPermission.perm)
;   (v0: a) (v1: a) (r: Pulse.Lib.GhostReference.ref a)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok q))
;   (__:
;   Prims.squash (FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (v0, p))
;         (FStar.Pervasives.Native.Some (v1, q)))) (__: Prims.unit) (__: Prims.unit)
;   (__: Prims.squash (v0 == v1)).
;   v0 == v1
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(143,2-143,21): check_return
; @Pulse.Lib.GhostReference.fst(143,2-143,21): Tm_Return
; @Pulse.Lib.GhostReference.fst(143,2-143,21): check_assert
; @Pulse.Lib.GhostReference.fst(143,2-143,21): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(142,2-142,21): check_assert
; @Pulse.Lib.GhostReference.fst(142,2-142,21): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(141,2-143,22): check_bind
; @Pulse.Lib.GhostReference.fst(141,2-143,22): Tm_Bind
; @Pulse.Lib.GhostReference.fst(141,2-143,22): check_bind
; @Pulse.Lib.GhostReference.fst(141,2-143,22): Tm_Bind
; @Pulse.Lib.GhostReference.fst(140,2-143,22): check_bind
; @Pulse.Lib.GhostReference.fst(140,2-143,22): Tm_Bind
; @Pulse.Lib.GhostReference.fst(140,2-143,22): check_bind
; @Pulse.Lib.GhostReference.fst(140,2-143,22): Tm_Bind
; @Pulse.Lib.GhostReference.fst(139,2-139,23): check_assert
; @Pulse.Lib.GhostReference.fst(139,2-139,23): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(138,2-138,23): check_assert
; @Pulse.Lib.GhostReference.fst(138,2-138,23): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(138,2-143,22): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.pts_to_injective_eq] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term)
      (@x10 Term)
      (@x11 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x6 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x1)))
       (HasType @x7 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x2)))
       (HasType
        @x8
        (Prims.squash
         (FStar.PCM.composable
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            @x3
            @x1))
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            @x4
            @x2)))))
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit)
       (HasType @x11 (Tm_refine_5aa920a17995d0f61a4f940906701385 a @x3 @x4)))
      ;; def=Pulse.Lib.GhostReference.fst(132,33-136,24); use=Pulse.Lib.GhostReference.fst(132,33-136,24)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(132,33-136,24); use=Pulse.Lib.GhostReference.fst(132,33-136,24)
       (= @x3 @x4)))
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

; QUERY ID: (Pulse.Lib.GhostReference.pts_to_injective_eq, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (p: PulseCore.FractionalPermission.perm) (q: PulseCore.FractionalPermission.perm)
;   (v0: a) (v1: a) (r: Pulse.Lib.GhostReference.ref a)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok q))
;   (__:
;   Prims.squash (FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (v0, p))
;         (FStar.Pervasives.Native.Some (v1, q)))) (__: Prims.unit).
;   Pulse.Lib.PCM.Fraction.perm_ok q
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(143,2-143,21): check_assert
; @Pulse.Lib.GhostReference.fst(143,2-143,21): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(142,2-142,21): check_assert
; @Pulse.Lib.GhostReference.fst(142,2-142,21): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(141,2-143,22): check_bind
; @Pulse.Lib.GhostReference.fst(141,2-143,22): Tm_Bind
; @Pulse.Lib.GhostReference.fst(141,2-143,22): check_bind
; @Pulse.Lib.GhostReference.fst(141,2-143,22): Tm_Bind
; @Pulse.Lib.GhostReference.fst(140,2-143,22): check_bind
; @Pulse.Lib.GhostReference.fst(140,2-143,22): Tm_Bind
; @Pulse.Lib.GhostReference.fst(140,2-143,22): check_bind
; @Pulse.Lib.GhostReference.fst(140,2-143,22): Tm_Bind
; @Pulse.Lib.GhostReference.fst(139,2-139,23): check_assert
; @Pulse.Lib.GhostReference.fst(139,2-139,23): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(138,2-138,23): check_assert
; @Pulse.Lib.GhostReference.fst(138,2-138,23): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(138,2-143,22): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.pts_to_injective_eq] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x6 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x1)))
       (HasType @x7 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x2)))
       (HasType
        @x8
        (Prims.squash
         (FStar.PCM.composable
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            @x3
            @x1))
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            @x4
            @x2)))))
       (HasType @x9 Prims.unit))
      ;; def=Pulse.Lib.GhostReference.fst(143,17-143,18); use=Pulse.Lib.GhostReference.fst(30,37-143,18)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(143,17-143,18); use=Pulse.Lib.GhostReference.fst(30,37-143,18)
       (Valid
        ;; def=Pulse.Lib.GhostReference.fst(143,17-143,18); use=Pulse.Lib.GhostReference.fst(30,37-143,18)
        (Pulse.Lib.PCM.Fraction.perm_ok @x2))))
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

; QUERY ID: (Pulse.Lib.GhostReference.pts_to_injective_eq, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (p: PulseCore.FractionalPermission.perm) (q: PulseCore.FractionalPermission.perm)
;   (v0: a) (v1: a) (r: Pulse.Lib.GhostReference.ref a)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p))
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok q))
;   (__:
;   Prims.squash (FStar.PCM.composable Pulse.Lib.PCM.Fraction.pcm_frac
;         (FStar.Pervasives.Native.Some (v0, p))
;         (FStar.Pervasives.Native.Some (v1, q)))) (__: Prims.unit).
;   Pulse.Lib.PCM.Fraction.perm_ok p
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(142,2-142,21): check_assert
; @Pulse.Lib.GhostReference.fst(142,2-142,21): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(141,2-143,22): check_bind
; @Pulse.Lib.GhostReference.fst(141,2-143,22): Tm_Bind
; @Pulse.Lib.GhostReference.fst(141,2-143,22): check_bind
; @Pulse.Lib.GhostReference.fst(141,2-143,22): Tm_Bind
; @Pulse.Lib.GhostReference.fst(140,2-143,22): check_bind
; @Pulse.Lib.GhostReference.fst(140,2-143,22): Tm_Bind
; @Pulse.Lib.GhostReference.fst(140,2-143,22): check_bind
; @Pulse.Lib.GhostReference.fst(140,2-143,22): Tm_Bind
; @Pulse.Lib.GhostReference.fst(139,2-139,23): check_assert
; @Pulse.Lib.GhostReference.fst(139,2-139,23): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(138,2-138,23): check_assert
; @Pulse.Lib.GhostReference.fst(138,2-138,23): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(138,2-143,22): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.pts_to_injective_eq] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 PulseCore.FractionalPermission.perm)
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x6 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x1)))
       (HasType @x7 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x2)))
       (HasType
        @x8
        (Prims.squash
         (FStar.PCM.composable
          a
          (Pulse.Lib.PCM.Fraction.fractional a @x0)
          (Pulse.Lib.PCM.Fraction.pcm_frac a @x0)
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            @x3
            @x1))
          (FStar.Pervasives.Native.Some
           a
           (FStar.Pervasives.Native.tuple2 a U_zero @x0 PulseCore.FractionalPermission.perm)
           (FStar.Pervasives.Native.Mktuple2
            a
            U_zero
            @x0
            PulseCore.FractionalPermission.perm
            @x4
            @x2)))))
       (HasType @x9 Prims.unit))
      ;; def=Pulse.Lib.GhostReference.fst(142,17-142,18); use=Pulse.Lib.GhostReference.fst(30,37-142,18)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(142,17-142,18); use=Pulse.Lib.GhostReference.fst(30,37-142,18)
       (Valid
        ;; def=Pulse.Lib.GhostReference.fst(142,17-142,18); use=Pulse.Lib.GhostReference.fst(30,37-142,18)
        (Pulse.Lib.PCM.Fraction.perm_ok @x1))))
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

; QUERY ID: (Pulse.Lib.GhostReference.pts_to_injective_eq, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (p: PulseCore.FractionalPermission.perm)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (v: a)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p)).
;   p <=. 1.0R
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(155,2-155,20): check_return
; @Pulse.Lib.GhostReference.fst(155,2-155,20): Tm_Return
; @Pulse.Lib.GhostReference.fst(155,2-155,20): check_assert
; @Pulse.Lib.GhostReference.fst(155,2-155,20): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(154,2-154,22): check_assert
; @Pulse.Lib.GhostReference.fst(154,2-154,22): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(154,2-155,21): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.pts_to_perm_bound] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x3 @x0)
       (HasType @x4 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x1))))
      ;; def=Pulse.Lib.GhostReference.fst(152,16-152,26); use=Pulse.Lib.GhostReference.fst(152,16-152,26)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(152,16-152,26); use=Pulse.Lib.GhostReference.fst(152,16-152,26)
       (Valid
        ;; def=Pulse.Lib.GhostReference.fst(152,16-152,26); use=Pulse.Lib.GhostReference.fst(152,16-152,26)
        (FStar.Real.op_Less_Equals_Dot @x1 (BoxReal 1.0)))))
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

; QUERY ID: (Pulse.Lib.GhostReference.pts_to_perm_bound, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (p: PulseCore.FractionalPermission.perm)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (v: a)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p))
;   (_fret: Prims.unit)
;   (__: Prims.squash (p <=. 1.0R)).
;   p <=. 1.0R
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(155,2-155,20): check_return
; @Pulse.Lib.GhostReference.fst(155,2-155,20): Tm_Return
; @Pulse.Lib.GhostReference.fst(155,2-155,20): check_assert
; @Pulse.Lib.GhostReference.fst(155,2-155,20): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(154,2-154,22): check_assert
; @Pulse.Lib.GhostReference.fst(154,2-154,22): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(154,2-155,21): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.pts_to_perm_bound] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x3 @x0)
       (HasType @x4 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x1)))
       (HasType @x5 Prims.unit)
       (HasType @x6 (Prims.squash (FStar.Real.op_Less_Equals_Dot @x1 (BoxReal 1.0)))))
      ;; def=Pulse.Lib.GhostReference.fst(152,16-152,26); use=Pulse.Lib.GhostReference.fst(152,16-152,26)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(152,16-152,26); use=Pulse.Lib.GhostReference.fst(152,16-152,26)
       (Valid
        ;; def=Pulse.Lib.GhostReference.fst(152,16-152,26); use=Pulse.Lib.GhostReference.fst(152,16-152,26)
        (FStar.Real.op_Less_Equals_Dot @x1 (BoxReal 1.0)))))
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

; QUERY ID: (Pulse.Lib.GhostReference.pts_to_perm_bound, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (p: PulseCore.FractionalPermission.perm)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (v: a)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p)).
;   Pulse.Lib.PCM.Fraction.perm_ok p
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(155,2-155,20): check_assert
; @Pulse.Lib.GhostReference.fst(155,2-155,20): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(154,2-154,22): check_assert
; @Pulse.Lib.GhostReference.fst(154,2-154,22): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(154,2-155,21): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.pts_to_perm_bound] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x3 @x0)
       (HasType @x4 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x1))))
      ;; def=Pulse.Lib.GhostReference.fst(155,17-155,18); use=Pulse.Lib.GhostReference.fst(30,37-155,18)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(155,17-155,18); use=Pulse.Lib.GhostReference.fst(30,37-155,18)
       (Valid
        ;; def=Pulse.Lib.GhostReference.fst(155,17-155,18); use=Pulse.Lib.GhostReference.fst(30,37-155,18)
        (Pulse.Lib.PCM.Fraction.perm_ok @x1))))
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

; QUERY ID: (Pulse.Lib.GhostReference.pts_to_perm_bound, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null (Universe Term Term) Term)
(declare-fun Pulse.Lib.GhostPCMReference.null_core_ghost_pcm_ref (Dummy_sort) Term)
(declare-fun Pulse.Lib.GhostReference.null (Universe Term) Term)
; Equation for Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(32,4-32,22); use=Pulse.Lib.GhostPCMReference.fsti(32,4-32,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null @u0 @x1 @x2)
     (Pulse.Lib.GhostPCMReference.null_core_ghost_pcm_ref Dummy_value))
    :pattern ((Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null @u0 @x1 @x2))
    :qid equation_Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null))
  :named equation_Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null))
; Equation for Pulse.Lib.GhostReference.null
;;; Fact-ids: Name Pulse.Lib.GhostReference.null; Namespace Pulse.Lib.GhostReference
(assert
 (! ;; def=Pulse.Lib.GhostReference.fst(27,4-27,8); use=Pulse.Lib.GhostReference.fst(27,4-27,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Pulse.Lib.GhostReference.null @u0 @x1)
     (Pulse.Lib.GhostPCMReference.null_core_ghost_pcm_ref Dummy_value))
    :pattern ((Pulse.Lib.GhostReference.null @u0 @x1))
    :qid equation_Pulse.Lib.GhostReference.null))
  :named equation_Pulse.Lib.GhostReference.null))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(32,4-32,22); use=Pulse.Lib.GhostPCMReference.fsti(32,4-32,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType
      (Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null @u0 @x1 @x2)
      (Pulse.Lib.GhostPCMReference.ghost_pcm_ref @u0 @x1 @x2)))
    :pattern ((Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null @u0 @x1 @x2))
    :qid typing_Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null))
  :named typing_Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.null_core_ghost_pcm_ref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(27,4-27,27); use=Pulse.Lib.GhostPCMReference.fsti(27,4-27,27)
  (forall ((@u0 Dummy_sort))
   (! (HasType
     (Pulse.Lib.GhostPCMReference.null_core_ghost_pcm_ref @u0)
     Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref)
    :pattern ((Pulse.Lib.GhostPCMReference.null_core_ghost_pcm_ref @u0))
    :qid typing_Pulse.Lib.GhostPCMReference.null_core_ghost_pcm_ref))
  :named typing_Pulse.Lib.GhostPCMReference.null_core_ghost_pcm_ref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostReference.null; Namespace Pulse.Lib.GhostReference
(assert
 (! ;; def=Pulse.Lib.GhostReference.fst(27,4-27,8); use=Pulse.Lib.GhostReference.fst(27,4-27,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.Lib.GhostReference.null @u0 @x1) (Pulse.Lib.GhostReference.ref @u0 @x1)))
    :pattern ((Pulse.Lib.GhostReference.null @u0 @x1))
    :qid typing_Pulse.Lib.GhostReference.null))
  :named typing_Pulse.Lib.GhostReference.null))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_8732927277c683ba1c3499b00621ee22 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostReference.fst(160,51-165,22); use=Pulse.Lib.GhostReference.fst(25,33-165,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_8732927277c683ba1c3499b00621ee22 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8732927277c683ba1c3499b00621ee22 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8732927277c683ba1c3499b00621ee22))
  :named refinement_kinding_Tm_refine_8732927277c683ba1c3499b00621ee22))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostReference.fst(160,51-165,22); use=Pulse.Lib.GhostReference.fst(25,33-165,22)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8732927277c683ba1c3499b00621ee22 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.GhostReference.fst(160,51-165,22); use=Pulse.Lib.GhostReference.fst(25,33-165,22)
      (not
       ;; def=Pulse.Lib.GhostReference.fst(160,51-165,22); use=Pulse.Lib.GhostReference.fst(25,33-165,22)
       (=
        @x3
        (Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null
         @u2
         (Pulse.Lib.PCM.Fraction.fractional @u2 @x4)
         (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8732927277c683ba1c3499b00621ee22 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_8732927277c683ba1c3499b00621ee22))
  :named refinement_interpretation_Tm_refine_8732927277c683ba1c3499b00621ee22))
; haseq for Tm_refine_8732927277c683ba1c3499b00621ee22
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostReference.fst(160,51-165,22); use=Pulse.Lib.GhostReference.fst(25,33-165,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8732927277c683ba1c3499b00621ee22 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8732927277c683ba1c3499b00621ee22 @u0 @x1 @x2))))
    :qid haseqTm_refine_8732927277c683ba1c3499b00621ee22))
  :named haseqTm_refine_8732927277c683ba1c3499b00621ee22))
; Encoding query formula : forall (a: Type)
;   (p: PulseCore.FractionalPermission.perm)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (v: a)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p))
;   (__: Prims.unit)
;   (__:
;   Prims.squash (~(r ==
;         Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null Pulse.Lib.PCM.Fraction.pcm_frac))).
;   ~(r == Pulse.Lib.GhostReference.null)
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(166,2-166,20): check_return
; @Pulse.Lib.GhostReference.fst(166,2-166,20): Tm_Return
; @Pulse.Lib.GhostReference.fst(166,2-166,20): check_assert
; @Pulse.Lib.GhostReference.fst(166,2-166,20): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(165,2-166,21): check_bind
; @Pulse.Lib.GhostReference.fst(165,2-166,21): Tm_Bind
; @Pulse.Lib.GhostReference.fst(165,2-166,21): check_bind
; @Pulse.Lib.GhostReference.fst(165,2-166,21): Tm_Bind
; @Pulse.Lib.GhostReference.fst(164,2-164,22): check_assert
; @Pulse.Lib.GhostReference.fst(164,2-164,22): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(164,2-166,21): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.pts_to_not_null] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x3 @x0)
       (HasType @x4 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x1)))
       (HasType @x5 Prims.unit)
       (HasType @x6 (Tm_refine_8732927277c683ba1c3499b00621ee22 a @x2 @x0)))
      ;; def=Pulse.Lib.GhostReference.fst(25,4-162,18); use=Pulse.Lib.GhostReference.fst(160,47-162,27)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(25,4-162,18); use=Pulse.Lib.GhostReference.fst(160,47-162,27)
       (not
        ;; def=Pulse.Lib.GhostReference.fst(25,4-162,18); use=Pulse.Lib.GhostReference.fst(160,47-162,27)
        (= @x2 (Pulse.Lib.GhostReference.null a @x0)))))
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

; QUERY ID: (Pulse.Lib.GhostReference.pts_to_not_null, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_8732927277c683ba1c3499b00621ee22 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostReference.fst(160,51-165,22); use=Pulse.Lib.GhostReference.fst(25,33-165,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_8732927277c683ba1c3499b00621ee22 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8732927277c683ba1c3499b00621ee22 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8732927277c683ba1c3499b00621ee22))
  :named refinement_kinding_Tm_refine_8732927277c683ba1c3499b00621ee22))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostReference.fst(160,51-165,22); use=Pulse.Lib.GhostReference.fst(25,33-165,22)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8732927277c683ba1c3499b00621ee22 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.GhostReference.fst(160,51-165,22); use=Pulse.Lib.GhostReference.fst(25,33-165,22)
      (not
       ;; def=Pulse.Lib.GhostReference.fst(160,51-165,22); use=Pulse.Lib.GhostReference.fst(25,33-165,22)
       (=
        @x3
        (Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null
         @u2
         (Pulse.Lib.PCM.Fraction.fractional @u2 @x4)
         (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8732927277c683ba1c3499b00621ee22 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_8732927277c683ba1c3499b00621ee22))
  :named refinement_interpretation_Tm_refine_8732927277c683ba1c3499b00621ee22))
; haseq for Tm_refine_8732927277c683ba1c3499b00621ee22
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostReference.fst(160,51-165,22); use=Pulse.Lib.GhostReference.fst(25,33-165,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8732927277c683ba1c3499b00621ee22 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8732927277c683ba1c3499b00621ee22 @u0 @x1 @x2))))
    :qid haseqTm_refine_8732927277c683ba1c3499b00621ee22))
  :named haseqTm_refine_8732927277c683ba1c3499b00621ee22))
(declare-fun Tm_refine_3c233fc9971a41948530361ddcfbf8e0 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostReference.fst(25,4-162,18); use=Pulse.Lib.GhostReference.fst(160,47-162,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_3c233fc9971a41948530361ddcfbf8e0 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_3c233fc9971a41948530361ddcfbf8e0 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3c233fc9971a41948530361ddcfbf8e0))
  :named refinement_kinding_Tm_refine_3c233fc9971a41948530361ddcfbf8e0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostReference.fst(25,4-162,18); use=Pulse.Lib.GhostReference.fst(160,47-162,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3c233fc9971a41948530361ddcfbf8e0 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.GhostReference.fst(25,4-162,18); use=Pulse.Lib.GhostReference.fst(160,47-162,27)
      (not
       ;; def=Pulse.Lib.GhostReference.fst(25,4-162,18); use=Pulse.Lib.GhostReference.fst(160,47-162,27)
       (= @x3 (Pulse.Lib.GhostReference.null @u2 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3c233fc9971a41948530361ddcfbf8e0 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_3c233fc9971a41948530361ddcfbf8e0))
  :named refinement_interpretation_Tm_refine_3c233fc9971a41948530361ddcfbf8e0))
; haseq for Tm_refine_3c233fc9971a41948530361ddcfbf8e0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostReference.fst(25,4-162,18); use=Pulse.Lib.GhostReference.fst(160,47-162,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3c233fc9971a41948530361ddcfbf8e0 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_3c233fc9971a41948530361ddcfbf8e0 @u0 @x1 @x2))))
    :qid haseqTm_refine_3c233fc9971a41948530361ddcfbf8e0))
  :named haseqTm_refine_3c233fc9971a41948530361ddcfbf8e0))
; Encoding query formula : forall (a: Type)
;   (p: PulseCore.FractionalPermission.perm)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (v: a)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p))
;   (__: Prims.unit)
;   (__:
;   Prims.squash (~(r ==
;         Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null Pulse.Lib.PCM.Fraction.pcm_frac)))
;   (__: Prims.unit)
;   (__: Prims.squash (~(r == Pulse.Lib.GhostReference.null))).
;   ~(r == Pulse.Lib.GhostReference.null)
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(166,2-166,20): check_return
; @Pulse.Lib.GhostReference.fst(166,2-166,20): Tm_Return
; @Pulse.Lib.GhostReference.fst(166,2-166,20): check_assert
; @Pulse.Lib.GhostReference.fst(166,2-166,20): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(165,2-166,21): check_bind
; @Pulse.Lib.GhostReference.fst(165,2-166,21): Tm_Bind
; @Pulse.Lib.GhostReference.fst(165,2-166,21): check_bind
; @Pulse.Lib.GhostReference.fst(165,2-166,21): Tm_Bind
; @Pulse.Lib.GhostReference.fst(164,2-164,22): check_assert
; @Pulse.Lib.GhostReference.fst(164,2-164,22): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(164,2-166,21): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.pts_to_not_null] (...)’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x3 @x0)
       (HasType @x4 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x1)))
       (HasType @x5 Prims.unit)
       (HasType @x6 (Tm_refine_8732927277c683ba1c3499b00621ee22 a @x2 @x0))
       (HasType @x7 Prims.unit)
       (HasType @x8 (Tm_refine_3c233fc9971a41948530361ddcfbf8e0 a @x2 @x0)))
      ;; def=Pulse.Lib.GhostReference.fst(25,4-162,18); use=Pulse.Lib.GhostReference.fst(160,47-162,27)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(25,4-162,18); use=Pulse.Lib.GhostReference.fst(160,47-162,27)
       (not
        ;; def=Pulse.Lib.GhostReference.fst(25,4-162,18); use=Pulse.Lib.GhostReference.fst(160,47-162,27)
        (= @x2 (Pulse.Lib.GhostReference.null a @x0)))))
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

; QUERY ID: (Pulse.Lib.GhostReference.pts_to_not_null, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_8732927277c683ba1c3499b00621ee22 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostReference.fst(160,51-165,22); use=Pulse.Lib.GhostReference.fst(25,33-165,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_8732927277c683ba1c3499b00621ee22 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8732927277c683ba1c3499b00621ee22 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8732927277c683ba1c3499b00621ee22))
  :named refinement_kinding_Tm_refine_8732927277c683ba1c3499b00621ee22))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostReference.fst(160,51-165,22); use=Pulse.Lib.GhostReference.fst(25,33-165,22)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8732927277c683ba1c3499b00621ee22 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.GhostReference.fst(160,51-165,22); use=Pulse.Lib.GhostReference.fst(25,33-165,22)
      (not
       ;; def=Pulse.Lib.GhostReference.fst(160,51-165,22); use=Pulse.Lib.GhostReference.fst(25,33-165,22)
       (=
        @x3
        (Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null
         @u2
         (Pulse.Lib.PCM.Fraction.fractional @u2 @x4)
         (Pulse.Lib.PCM.Fraction.pcm_frac @u2 @x4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8732927277c683ba1c3499b00621ee22 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_8732927277c683ba1c3499b00621ee22))
  :named refinement_interpretation_Tm_refine_8732927277c683ba1c3499b00621ee22))
; haseq for Tm_refine_8732927277c683ba1c3499b00621ee22
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostReference.fst(160,51-165,22); use=Pulse.Lib.GhostReference.fst(25,33-165,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8732927277c683ba1c3499b00621ee22 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8732927277c683ba1c3499b00621ee22 @u0 @x1 @x2))))
    :qid haseqTm_refine_8732927277c683ba1c3499b00621ee22))
  :named haseqTm_refine_8732927277c683ba1c3499b00621ee22))
; Encoding query formula : forall (a: Type)
;   (p: PulseCore.FractionalPermission.perm)
;   (r: Pulse.Lib.GhostReference.ref a)
;   (v: a)
;   (__: Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok p))
;   (__: Prims.unit)
;   (__:
;   Prims.squash (~(r ==
;         Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null Pulse.Lib.PCM.Fraction.pcm_frac))).
;   Pulse.Lib.PCM.Fraction.perm_ok p
; Context: While encoding a query
; @Pulse.Lib.GhostReference.fst(166,2-166,20): check_assert
; @Pulse.Lib.GhostReference.fst(166,2-166,20): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(165,2-166,21): check_bind
; @Pulse.Lib.GhostReference.fst(165,2-166,21): Tm_Bind
; @Pulse.Lib.GhostReference.fst(165,2-166,21): check_bind
; @Pulse.Lib.GhostReference.fst(165,2-166,21): Tm_Bind
; @Pulse.Lib.GhostReference.fst(164,2-164,22): check_assert
; @Pulse.Lib.GhostReference.fst(164,2-164,22): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostReference.fst(164,2-166,21): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostReference.pts_to_not_null] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 PulseCore.FractionalPermission.perm)
       (HasType @x2 (Pulse.Lib.GhostReference.ref a @x0))
       (HasType @x3 @x0)
       (HasType @x4 (Prims.squash (Pulse.Lib.PCM.Fraction.perm_ok @x1)))
       (HasType @x5 Prims.unit)
       (HasType @x6 (Tm_refine_8732927277c683ba1c3499b00621ee22 a @x2 @x0)))
      ;; def=Pulse.Lib.GhostReference.fst(166,17-166,18); use=Pulse.Lib.GhostReference.fst(30,37-166,18)
      (or
       label_1
       ;; def=Pulse.Lib.GhostReference.fst(166,17-166,18); use=Pulse.Lib.GhostReference.fst(30,37-166,18)
       (Valid
        ;; def=Pulse.Lib.GhostReference.fst(166,17-166,18); use=Pulse.Lib.GhostReference.fst(30,37-166,18)
        (Pulse.Lib.PCM.Fraction.perm_ok @x1))))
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

; QUERY ID: (Pulse.Lib.GhostReference.pts_to_not_null, 3)
; STATUS: unsat
