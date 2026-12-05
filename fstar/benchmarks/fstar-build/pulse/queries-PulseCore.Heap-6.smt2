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

(declare-fun FStar.FunctionalExtensionality.feq (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.is_restricted (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.on_domain (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.restricted_t (Universe Universe Term Term) Term)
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
(declare-fun FStar.PCM.__proj__Mkpcm__item__p (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine@tok (Universe) Term)
(declare-fun FStar.PCM.composable (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.lem_assoc_l (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_assoc_r (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_commutative (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_is_unit (Universe Term Term) Term)
(declare-fun FStar.PCM.op (Universe Term Term Term Term) Term)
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
(declare-fun FStar.Pervasives.Native.__proj__Some__item__v (Universe Term Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.option (Universe Term) Term)
; token
(declare-fun FStar.Pervasives.Native.option@tok (Universe) Term)
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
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
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
; Constructor
(declare-fun Prims.Mkdtuple2 (Universe Universe Term Term Term Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@0 (Term) Universe)
; Projector
(declare-fun Prims.Mkdtuple2_@1 (Term) Universe)
; Projector
(declare-fun Prims.Mkdtuple2_@_1 (Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@_2 (Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@a (Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@b (Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
; Constructor
(declare-fun Prims.dtuple2 (Universe Universe Term Term) Term)
; token
(declare-fun Prims.dtuple2@tok (Universe Universe) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_iff (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.unit () Term)
; Constructor
(declare-fun PulseCore.Heap.Ref (Universe Term Term Term) Term)
; Projector
(declare-fun PulseCore.Heap.Ref_@0 (Term) Universe)
; Projector
(declare-fun PulseCore.Heap.Ref_@a (Term) Term)
; Projector
(declare-fun PulseCore.Heap.Ref_@p (Term) Term)
; Projector
(declare-fun PulseCore.Heap.Ref_@v (Term) Term)
(declare-fun PulseCore.Heap.a_heap_prop (Universe) Term)
(declare-fun PulseCore.Heap.action (Universe Universe Term Term Term Term) Term)
(declare-fun PulseCore.Heap.addr () Term)
(declare-fun PulseCore.Heap.as_slprop (Universe Term) Term)
; Constructor
(declare-fun PulseCore.Heap.cell (Universe) Term)
(declare-fun PulseCore.Heap.contains_addr (Universe Term Term) Term)
(declare-fun PulseCore.Heap.ctr (Universe Term) Term)
(declare-fun PulseCore.Heap.disjoint (Universe Term Term) Term)
(declare-fun PulseCore.Heap.disjoint_addr (Universe Term Term Term) Term)
(declare-fun PulseCore.Heap.disjoint_cells (Universe Term Term) Term)
(declare-fun PulseCore.Heap.equiv (Universe Term Term) Term)
(declare-fun PulseCore.Heap.frame_related_heaps (Universe Term Term Term Term Term Term) Term)
(declare-fun PulseCore.Heap.full_cell (Universe Term) Term)
(declare-fun PulseCore.Heap.full_heap (Universe) Term)
(declare-fun PulseCore.Heap.full_heap_pred (Universe Term) Term)
(declare-fun PulseCore.Heap.full_hheap (Universe Term) Term)
(declare-fun PulseCore.Heap.heap (Universe) Term)
(declare-fun PulseCore.Heap.heap_prop_is_affine (Universe Term) Term)
(declare-fun PulseCore.Heap.hheap (Universe Term) Term)
(declare-fun PulseCore.Heap.interp (Universe Term Term) Term)
(declare-fun PulseCore.Heap.is_frame_preserving (Universe Universe Term Term Term Term Term) Term)
(declare-fun PulseCore.Heap.join (Universe Term Term) Term)
(declare-fun PulseCore.Heap.join_cells (Universe Term Term) Term)
(declare-fun PulseCore.Heap.max (Term Term) Term)
(declare-fun PulseCore.Heap.mem_equiv (Universe Term Term) Term)
(declare-fun PulseCore.Heap.pre_action (Universe Universe Term Term Term) Term)
(declare-fun PulseCore.Heap.select (Universe Term Term) Term)
(declare-fun PulseCore.Heap.select_addr (Universe Term Term) Term)
(declare-fun PulseCore.Heap.slprop (Universe) Term)
(declare-fun PulseCore.Heap.star (Universe Term Term) Term)
(declare-fun Tm_abs_0403302e7773b69e99d2d6ab98534dee (Universe Term Term Term Term Term) Term)
(declare-fun Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae (Universe Term) Term)
(declare-fun Tm_abs_39d1a0b31ce58bc393c82ba27178c396 (Universe Term) Term)
(declare-fun Tm_abs_520c1999e88cc0354a39b631f422ea87 (Universe Term Term) Term)
(declare-fun Tm_abs_57011c67b0df6a4b0efffe9cc92c079a (Universe Term Term Term Term) Term)
(declare-fun Tm_abs_6a96268ccffe37b01d2a0ef727c30b51 (Universe) Term)
(declare-fun Tm_abs_7ae4b74ad2694204c5d0733b63d0a941 (Universe Term Term) Term)
(declare-fun Tm_abs_9de60329f3d7ead1ddfa855c57c11ade (Universe Term Term Term) Term)
(declare-fun Tm_abs_a75cec2915107c0935a4203c94bd84c7 (Term Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3 (Universe Term Term) Term)
(declare-fun Tm_abs_c2fc6a29c3e574c45ed07f751607e4a9 (Universe Term Term) Term)
(declare-fun Tm_abs_d953a3405f1683da0c7c32990e0291d8 (Term Universe Universe Term) Term)
(declare-fun Tm_abs_e386b0e01fdb6ca18758017a239533db (Universe Term Term Term Term) Term)
(declare-fun Tm_abs_f1b265c5e7e3ac8d2a222642fc09296f (Universe Term Term) Term)
; x: a -> Prims.GTot Type
(declare-fun Tm_arrow_0ef7e23917f1728df7914782b4b55db1 (Term Universe Universe) Term)
; i: Prims.nat -> Prims.prop
(declare-fun Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6 () Term)
; projectee: pcm a -> _: a -> Prims.prop
(declare-fun Tm_arrow_332060865f066facd747a5d9fce4066e (Universe) Term)
; h0: full_hheap (star fp frame) -> Prims.GTot prop
(declare-fun Tm_arrow_3a7e6f6db8399252bf2b918b64d38832 (Universe Term Term) Term)
; x: a -> y: a -> z: a{p.composable y z /\ p.composable x (p.op y z)}   -> FStar.Pervasives.Lemma     (ensures p.composable x y /\ p.composable (p.op x y) z /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d (Term Universe Term) Term)
; x: a -> b x
(declare-fun Tm_arrow_505f8adb466dc430d209c7de298af914 (Term Term Universe Universe) Term)
; x: a -> FStar.Pervasives.Lemma (ensures p.composable x p.one /\ p.op x p.one == x)
(declare-fun Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e (Term Universe Term) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; a: addr -> Prims.GTot prop
(declare-fun Tm_arrow_6e9d76b9dcc3aa97cdda046b1588303d () Term)
; _: heap -> Type0
(declare-fun Tm_arrow_73d5d5d80a01c15d2b4305fde17fdb59 (Universe) Term)
; _: heap -> prop
(declare-fun Tm_arrow_89c3c0ec52f454f058805668bfef6aed (Universe) Term)
; _: full_hheap fp -> x: a & full_hheap (fp' x)
(declare-fun Tm_arrow_8cd2461ae5329a7c6c5b3d8988cb33ac (Universe Term Universe Term Term) Term)
; a: addr{contains_addr h a} -> Prims.GTot prop
(declare-fun Tm_arrow_a5cbe5181bb8f515567703c925741af6 (Universe Term) Term)
; _: a -> slprop
(declare-fun Tm_arrow_ada200d99071a6efc8d933c91b58b623 (Term Universe Universe) Term)
; projectee: pcm' a -> x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_b3fac581c29dc335883c32c911e60a35 (Universe) Term)
; projectee: pcm' a -> symrel a
(declare-fun Tm_arrow_c71e8e57f344346f459228466fb8d275 (Universe) Term)
; frame: slprop -> Prims.GTot prop
(declare-fun Tm_arrow_d1141e7ff956ae2b992be6a4e23f49b2 (Universe) Term)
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
(declare-fun Tm_refine_1879502cd153d2bb8838cf8e6baccd33 (Universe Term) Term)
(declare-fun Tm_refine_1b732c4beb09d56c1bc21f3669392fe2 (Universe Term) Term)
(declare-fun Tm_refine_269edae4cc25f2bd50f7b4f690174694 (Universe) Term)
(declare-fun Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb (Universe Term) Term)
(declare-fun Tm_refine_4cd10bd9030a21782d7ce798a4b9456e (Universe Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_5560cafeb842afd361005bcb9ebdfb63 (Universe Universe Term Term Term Term) Term)
(declare-fun Tm_refine_8e674d733943b7a0a4e1fd1da53454ca (Universe Term) Term)
(declare-fun Tm_refine_98377f503f1cdeb250279da090599530 (Universe) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a94de11175d00fdbbdf07b37c09f231c (Universe Universe Term Term) Term)
(declare-fun Tm_refine_b12092c65c1c48799fb8f0642b431935 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b8db5a672f5081a8d8af76d8f5919128 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db (Universe Term) Term)
(declare-fun Tm_refine_d19534a0bb80160c41d95f9649f0003f (Universe Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_e4bacacd37ffee86dbfec609a586dee4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_e999f29571cb29862018b18f47c1eeaf (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_f12c85a454095668d79ddceb173771c5 (Universe) Term)
(declare-fun Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_fc306130bd395973e91f08919f8e5503 (Universe Term) Term)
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
; Discriminator definition
(define-fun is-Prims.Mkdtuple2 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 266)
  (=
   __@x0
   (Prims.Mkdtuple2
    (Prims.Mkdtuple2_@0 __@x0)
    (Prims.Mkdtuple2_@1 __@x0)
    (Prims.Mkdtuple2_@a __@x0)
    (Prims.Mkdtuple2_@b __@x0)
    (Prims.Mkdtuple2_@_1 __@x0)
    (Prims.Mkdtuple2_@_2 __@x0)))))
; Discriminator definition
(define-fun is-PulseCore.Heap.Ref ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 112)
  (=
   __@x0
   (PulseCore.Heap.Ref
    (PulseCore.Heap.Ref_@0 __@x0)
    (PulseCore.Heap.Ref_@a __@x0)
    (PulseCore.Heap.Ref_@p __@x0)
    (PulseCore.Heap.Ref_@v __@x0)))))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Heap.extend_alt; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_0d79ef421f9fbffb050054a54d8fadc6))
  :named @kick_partial_app_0d79ef421f9fbffb050054a54d8fadc6))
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
;;; Fact-ids: Name PulseCore.Heap.extend; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_15e8b1c26f7b3f0d480e80fcc8a40ccb))
  :named @kick_partial_app_15e8b1c26f7b3f0d480e80fcc8a40ccb))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Heap.upd_action; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_1d833cbaf32198cd9053ce4e760063db))
  :named @kick_partial_app_1d833cbaf32198cd9053ce4e760063db))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Heap.full_cell; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_2a711a0c01ef03e5539f4e41056d297e))
  :named @kick_partial_app_2a711a0c01ef03e5539f4e41056d297e))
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
;;; Fact-ids: Name PulseCore.Heap.select_refine_pre; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_509597d8f09b48809e9f8db1453195b1))
  :named @kick_partial_app_509597d8f09b48809e9f8db1453195b1))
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
;;; Fact-ids: Name PulseCore.Heap.upd_gen_fp1; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_a243b7acd7dfd12b9b0b2f86c9a54f48))
  :named @kick_partial_app_a243b7acd7dfd12b9b0b2f86c9a54f48))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Heap.upd_gen_fp0; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_abec1a93978b7a9f9c477913def11d36))
  :named @kick_partial_app_abec1a93978b7a9f9c477913def11d36))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Heap.free_action; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_aeb8eece7fd3bc0474305162c560d9bf))
  :named @kick_partial_app_aeb8eece7fd3bc0474305162c560d9bf))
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
;;; Fact-ids: Name PulseCore.Heap.sel_v; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_cff5dc38b575e96a490c4e85b4bfe8e0))
  :named @kick_partial_app_cff5dc38b575e96a490c4e85b4bfe8e0))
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
; kick_partial_app
;;; Fact-ids: Name PulseCore.Heap.select_refine; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_f188dabce32e1adf17a7570de93d2240))
  :named @kick_partial_app_f188dabce32e1adf17a7570de93d2240))
; interpretation_Tm_arrow_505f8adb466dc430d209c7de298af914
;;; Fact-ids: Name FStar.FunctionalExtensionality.arrow; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(41,11-41,56); use=FStar.FunctionalExtensionality.fsti(41,42-41,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.FunctionalExtensionality.fsti(41,11-41,56); use=FStar.FunctionalExtensionality.fsti(41,42-41,56)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) (ApplyTT @x2 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.FunctionalExtensionality_interpretation_Tm_arrow_505f8adb466dc430d209c7de298af914.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x1 @x2 @u3 @u4)))
    :qid FStar.FunctionalExtensionality_interpretation_Tm_arrow_505f8adb466dc430d209c7de298af914))
  :named FStar.FunctionalExtensionality_interpretation_Tm_arrow_505f8adb466dc430d209c7de298af914))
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
; interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6
;;; Fact-ids: Name FStar.Seq.Properties.found; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(380,14-380,17); use=FStar.Seq.Properties.fsti(380,14-380,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
     (and
      ;; def=FStar.Seq.Properties.fsti(380,14-380,17); use=FStar.Seq.Properties.fsti(380,14-380,25)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Seq.Properties_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
    :qid FStar.Seq.Properties_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
  :named FStar.Seq.Properties_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
; interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,14-471,42); use=Prims.fst(471,28-471,42)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x1 @u2 @u3))
     (and
      ;; def=Prims.fst(471,14-471,42); use=Prims.fst(471,28-471,42)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) (Tm_type @u2)))
        :pattern ((ApplyTT @x0 @x4))
        :qid Prims_interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x1 @u2 @u3)))
    :qid Prims_interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
  :named Prims_interpretation_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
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
; interpretation_Tm_arrow_0ef7e23917f1728df7914782b4b55db1
;;; Fact-ids: Name PulseCore.Heap.pre_action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(395,16-395,17); use=PulseCore.Heap.fsti(397,21-397,45)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0ef7e23917f1728df7914782b4b55db1 @x1 @u2 @u3))
     (and
      ;; def=PulseCore.Heap.fsti(395,16-395,17); use=PulseCore.Heap.fsti(397,21-397,45)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) (Tm_type (U_succ @u2))))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.Heap_interpretation_Tm_arrow_0ef7e23917f1728df7914782b4b55db1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0ef7e23917f1728df7914782b4b55db1 @x1 @u2 @u3)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_0ef7e23917f1728df7914782b4b55db1))
  :named PulseCore.Heap_interpretation_Tm_arrow_0ef7e23917f1728df7914782b4b55db1))
; interpretation_Tm_arrow_3a7e6f6db8399252bf2b918b64d38832
;;; Fact-ids: Name PulseCore.Heap.is_frame_preserving; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(427,33-427,61); use=PulseCore.Heap.fsti(427,29-427,62)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3a7e6f6db8399252bf2b918b64d38832 @u1 @x2 @x3))
     (and
      ;; def=PulseCore.Heap.fsti(427,33-427,61); use=PulseCore.Heap.fsti(427,29-427,62)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.Heap.full_hheap @u1 (PulseCore.Heap.star @u1 @x2 @x3)))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.Heap_interpretation_Tm_arrow_3a7e6f6db8399252bf2b918b64d38832.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3a7e6f6db8399252bf2b918b64d38832 @u1 @x2 @x3)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_3a7e6f6db8399252bf2b918b64d38832))
  :named PulseCore.Heap_interpretation_Tm_arrow_3a7e6f6db8399252bf2b918b64d38832))
; interpretation_Tm_arrow_6e9d76b9dcc3aa97cdda046b1588303d
;;; Fact-ids: Name PulseCore.Heap.disjoint; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(85,38-85,42); use=PulseCore.Heap.fst(118,11-118,12)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_6e9d76b9dcc3aa97cdda046b1588303d)
     (and
      ;; def=PulseCore.Heap.fst(85,38-85,42); use=PulseCore.Heap.fst(118,11-118,12)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 PulseCore.Heap.addr) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.Heap_interpretation_Tm_arrow_6e9d76b9dcc3aa97cdda046b1588303d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_6e9d76b9dcc3aa97cdda046b1588303d))
    :qid PulseCore.Heap_interpretation_Tm_arrow_6e9d76b9dcc3aa97cdda046b1588303d))
  :named PulseCore.Heap_interpretation_Tm_arrow_6e9d76b9dcc3aa97cdda046b1588303d))
; interpretation_Tm_arrow_73d5d5d80a01c15d2b4305fde17fdb59
;;; Fact-ids: Name PulseCore.Heap.slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(306,16-306,20); use=PulseCore.Heap.fst(306,16-306,24)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_73d5d5d80a01c15d2b4305fde17fdb59 @u1))
     (and
      ;; def=PulseCore.Heap.fst(306,16-306,20); use=PulseCore.Heap.fst(306,16-306,24)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (PulseCore.Heap.heap @u1))
         (HasType (ApplyTT @x0 @x2) (Tm_type U_zero)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Heap_interpretation_Tm_arrow_73d5d5d80a01c15d2b4305fde17fdb59.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_73d5d5d80a01c15d2b4305fde17fdb59 @u1)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_73d5d5d80a01c15d2b4305fde17fdb59))
  :named PulseCore.Heap_interpretation_Tm_arrow_73d5d5d80a01c15d2b4305fde17fdb59))
; interpretation_Tm_arrow_89c3c0ec52f454f058805668bfef6aed
;;; Fact-ids: Name PulseCore.Heap.heap_prop_is_affine; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(147,27-147,43); use=PulseCore.Heap.fsti(147,27-147,43)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u1))
     (and
      ;; def=PulseCore.Heap.fsti(147,27-147,43); use=PulseCore.Heap.fsti(147,27-147,43)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (PulseCore.Heap.heap @u1)) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Heap_interpretation_Tm_arrow_89c3c0ec52f454f058805668bfef6aed.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u1)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_89c3c0ec52f454f058805668bfef6aed))
  :named PulseCore.Heap_interpretation_Tm_arrow_89c3c0ec52f454f058805668bfef6aed))
; interpretation_Tm_arrow_8cd2461ae5329a7c6c5b3d8988cb33ac
;;; Fact-ids: Name PulseCore.Heap.pre_action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(397,4-397,45); use=PulseCore.Heap.fsti(397,4-397,45)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8cd2461ae5329a7c6c5b3d8988cb33ac @u1 @x2 @u3 @x4 @x5))
     (and
      ;; def=PulseCore.Heap.fsti(397,4-397,45); use=PulseCore.Heap.fsti(397,4-397,45)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (PulseCore.Heap.full_hheap @u1 @x2))
         (HasType
          (ApplyTT @x0 @x6)
          (Prims.dtuple2
           @u3
           (U_succ @u1)
           @x4
           (Tm_abs_d953a3405f1683da0c7c32990e0291d8 @x4 @u1 @u3 @x5))))
        :pattern ((ApplyTT @x0 @x6))
        :qid PulseCore.Heap_interpretation_Tm_arrow_8cd2461ae5329a7c6c5b3d8988cb33ac.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8cd2461ae5329a7c6c5b3d8988cb33ac @u1 @x2 @u3 @x4 @x5)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_8cd2461ae5329a7c6c5b3d8988cb33ac))
  :named PulseCore.Heap_interpretation_Tm_arrow_8cd2461ae5329a7c6c5b3d8988cb33ac))
; interpretation_Tm_arrow_a5cbe5181bb8f515567703c925741af6
;;; Fact-ids: Name PulseCore.Heap.full_heap_pred; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(52,26-52,50); use=PulseCore.Heap.fst(720,9-720,10)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a5cbe5181bb8f515567703c925741af6 @u1 @x2))
     (and
      ;; def=PulseCore.Heap.fst(52,26-52,50); use=PulseCore.Heap.fst(720,9-720,10)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_4cd10bd9030a21782d7ce798a4b9456e @u1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.Heap_interpretation_Tm_arrow_a5cbe5181bb8f515567703c925741af6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a5cbe5181bb8f515567703c925741af6 @u1 @x2)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_a5cbe5181bb8f515567703c925741af6))
  :named PulseCore.Heap_interpretation_Tm_arrow_a5cbe5181bb8f515567703c925741af6))
; interpretation_Tm_arrow_ada200d99071a6efc8d933c91b58b623
;;; Fact-ids: Name PulseCore.Heap.h_exists_body; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(398,20-399,39); use=PulseCore.Heap.fst(399,24-399,39)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ada200d99071a6efc8d933c91b58b623 @x1 @u2 @u3))
     (and
      ;; def=PulseCore.Heap.fst(398,20-399,39); use=PulseCore.Heap.fst(399,24-399,39)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) (PulseCore.Heap.slprop @u2)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.Heap_interpretation_Tm_arrow_ada200d99071a6efc8d933c91b58b623.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ada200d99071a6efc8d933c91b58b623 @x1 @u2 @u3)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_ada200d99071a6efc8d933c91b58b623))
  :named PulseCore.Heap_interpretation_Tm_arrow_ada200d99071a6efc8d933c91b58b623))
; interpretation_Tm_arrow_d1141e7ff956ae2b992be6a4e23f49b2
;;; Fact-ids: Name PulseCore.Heap.is_frame_preserving; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(427,17-427,27); use=PulseCore.Heap.fsti(427,9-427,28)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d1141e7ff956ae2b992be6a4e23f49b2 @u1))
     (and
      ;; def=PulseCore.Heap.fsti(427,17-427,27); use=PulseCore.Heap.fsti(427,9-427,28)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (PulseCore.Heap.slprop @u1)) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Heap_interpretation_Tm_arrow_d1141e7ff956ae2b992be6a4e23f49b2.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d1141e7ff956ae2b992be6a4e23f49b2 @u1)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_d1141e7ff956ae2b992be6a4e23f49b2))
  :named PulseCore.Heap_interpretation_Tm_arrow_d1141e7ff956ae2b992be6a4e23f49b2))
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
; Assumption: Prims.dtuple2__uu___haseq
;;; Fact-ids: Name Prims.dtuple2__uu___haseq; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x2 (Tm_type @u0))
        (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
        (forall ((@x4 Term) (@x5 Term))
         (! (implies
           (and (HasType @x4 @x2) (HasType @x5 (ApplyTT @x3 @x4)))
           (and (Valid (Prims.hasEq @u0 @x2)) (Valid (Prims.hasEq @u1 (ApplyTT @x3 @x4)))))
          :qid assumption_Prims.dtuple2__uu___haseq.2)))
       (Valid (Prims.hasEq (U_max @u0 @u1) (Prims.dtuple2 @u0 @u1 @x2 @x3))))
      :pattern ((Prims.hasEq (U_max @u0 @u1) (Prims.dtuple2 @u0 @u1 @x2 @x3)))
      :qid assumption_Prims.dtuple2__uu___haseq.1))
    :qid assumption_Prims.dtuple2__uu___haseq))
  :named assumption_Prims.dtuple2__uu___haseq))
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
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid constructor_distinct_FStar.Seq.Base.seq))
  :named constructor_distinct_FStar.Seq.Base.seq))
; Constructor distinct
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 266 (Term_constr_id (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_Prims.Mkdtuple2))
  :named constructor_distinct_Prims.Mkdtuple2))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 257 (Term_constr_id (Prims.dtuple2 @u0 @u1 @x2 @x3)))
    :pattern ((Prims.dtuple2 @u0 @u1 @x2 @x3))
    :qid constructor_distinct_Prims.dtuple2))
  :named constructor_distinct_Prims.dtuple2))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(41,4-41,7); use=PulseCore.Heap.fsti(41,4-41,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 112 (Term_constr_id (PulseCore.Heap.Ref @u0 @x1 @x2 @x3)))
    :pattern ((PulseCore.Heap.Ref @u0 @x1 @x2 @x3))
    :qid constructor_distinct_PulseCore.Heap.Ref))
  :named constructor_distinct_PulseCore.Heap.Ref))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(40,5-40,9); use=PulseCore.Heap.fsti(40,5-40,9)
  (forall ((@u0 Universe))
   (! (= 106 (Term_constr_id (PulseCore.Heap.cell @u0)))
    :pattern ((PulseCore.Heap.cell @u0))
    :qid constructor_distinct_PulseCore.Heap.cell))
  :named constructor_distinct_PulseCore.Heap.cell))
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
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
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
      (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (Prims.dtuple2 @u1 @u2 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x8 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x7 @u2 @u1))
      (HasTypeFuel @u0 @x5 @x7)
      (HasTypeFuel @u0 @x6 (ApplyTT @x8 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (Prims.dtuple2 @u1 @u2 @x7 @x8)))
    :qid data_elim_Prims.Mkdtuple2))
  :named data_elim_Prims.Mkdtuple2))
; data constructor typing elim
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(41,4-41,7); use=PulseCore.Heap.fsti(41,4-41,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (PulseCore.Heap.Ref @u1 @x2 @x3 @x4) (PulseCore.Heap.cell @u1))
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.pcm @u1 @x2))
      (HasTypeFuel @u0 @x4 @x2)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (PulseCore.Heap.Ref @u1 @x2 @x3 @x4) (PulseCore.Heap.cell @u1)))
    :qid data_elim_PulseCore.Heap.Ref))
  :named data_elim_PulseCore.Heap.Ref))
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
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
      (HasTypeFuel @u0 @x5 @x3)
      (HasTypeFuel @u0 @x6 (ApplyTT @x4 @x5)))
     (HasTypeFuel @u0 (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6) (Prims.dtuple2 @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel @u0 (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6) (Prims.dtuple2 @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_Prims.Mkdtuple2@tok))
  :named data_typing_intro_Prims.Mkdtuple2@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(41,4-41,7); use=PulseCore.Heap.fsti(41,4-41,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.pcm @u1 @x2))
      (HasTypeFuel @u0 @x4 @x2))
     (HasTypeFuel @u0 (PulseCore.Heap.Ref @u1 @x2 @x3 @x4) (PulseCore.Heap.cell @u1)))
    :pattern ((HasTypeFuel @u0 (PulseCore.Heap.Ref @u1 @x2 @x3 @x4) (PulseCore.Heap.cell @u1)))
    :qid data_typing_intro_PulseCore.Heap.Ref@tok))
  :named data_typing_intro_PulseCore.Heap.Ref@tok))
; Equation for FStar.FunctionalExtensionality.feq
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,4-48,7); use=FStar.FunctionalExtensionality.fsti(48,4-48,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5)
     (Prims.l_Forall @u0 @x2 (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x2 @u0 @u1 @x3 @x4 @x5)))
    :pattern ((FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
    :qid defn_equation_FStar.FunctionalExtensionality.feq))
  :named defn_equation_FStar.FunctionalExtensionality.feq))
; Equation for PulseCore.Heap.disjoint
;;; Fact-ids: Name PulseCore.Heap.disjoint; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(116,4-116,12); use=PulseCore.Heap.fst(116,4-116,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Heap.disjoint @u0 @x1 @x2)
     (Prims.l_Forall
      U_zero
      PulseCore.Heap.addr
      (Tm_abs_520c1999e88cc0354a39b631f422ea87 @u0 @x1 @x2)))
    :pattern ((PulseCore.Heap.disjoint @u0 @x1 @x2))
    :qid defn_equation_PulseCore.Heap.disjoint))
  :named defn_equation_PulseCore.Heap.disjoint))
; Equation for PulseCore.Heap.equiv
;;; Fact-ids: Name PulseCore.Heap.equiv; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(196,4-196,9); use=PulseCore.Heap.fsti(196,4-196,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Heap.equiv @u0 @x1 @x2)
     (Prims.l_Forall
      (U_succ @u0)
      (PulseCore.Heap.heap @u0)
      (Tm_abs_f1b265c5e7e3ac8d2a222642fc09296f @u0 @x1 @x2)))
    :pattern ((PulseCore.Heap.equiv @u0 @x1 @x2))
    :qid defn_equation_PulseCore.Heap.equiv))
  :named defn_equation_PulseCore.Heap.equiv))
; Equation for PulseCore.Heap.frame_related_heaps
;;; Fact-ids: Name PulseCore.Heap.frame_related_heaps; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(442,4-442,23); use=PulseCore.Heap.fsti(442,4-442,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (PulseCore.Heap.frame_related_heaps @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Prims.l_imp
      (PulseCore.Heap.interp @u0 (PulseCore.Heap.star @u0 @x3 @x5) @x1)
      (Prims.l_and
       (PulseCore.Heap.interp @u0 (PulseCore.Heap.star @u0 @x4 @x5) @x2)
       (Prims.l_imp (Prims.b2t @x6) (Prims.eq2 (U_succ @u0) (PulseCore.Heap.full_heap @u0) @x1 @x2)))))
    :pattern ((PulseCore.Heap.frame_related_heaps @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid defn_equation_PulseCore.Heap.frame_related_heaps))
  :named defn_equation_PulseCore.Heap.frame_related_heaps))
; Equation for PulseCore.Heap.full_heap_pred
;;; Fact-ids: Name PulseCore.Heap.full_heap_pred; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(719,4-719,18); use=PulseCore.Heap.fst(719,4-719,18)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Heap.full_heap_pred @u0 @x1)
     (Prims.l_Forall
      U_zero
      (Tm_refine_4cd10bd9030a21782d7ce798a4b9456e @u0 @x1)
      (Tm_abs_39d1a0b31ce58bc393c82ba27178c396 @u0 @x1)))
    :pattern ((PulseCore.Heap.full_heap_pred @u0 @x1))
    :qid defn_equation_PulseCore.Heap.full_heap_pred))
  :named defn_equation_PulseCore.Heap.full_heap_pred))
; Equation for PulseCore.Heap.heap_prop_is_affine
;;; Fact-ids: Name PulseCore.Heap.heap_prop_is_affine; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(147,4-147,23); use=PulseCore.Heap.fsti(147,4-147,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Heap.heap_prop_is_affine @u0 @x1)
     (Prims.l_Forall
      (U_succ @u0)
      (PulseCore.Heap.heap @u0)
      (Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae @u0 @x1)))
    :pattern ((PulseCore.Heap.heap_prop_is_affine @u0 @x1))
    :qid defn_equation_PulseCore.Heap.heap_prop_is_affine))
  :named defn_equation_PulseCore.Heap.heap_prop_is_affine))
; Equation for PulseCore.Heap.is_frame_preserving
;;; Fact-ids: Name PulseCore.Heap.is_frame_preserving; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(420,4-420,23); use=PulseCore.Heap.fsti(420,4-420,23)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (PulseCore.Heap.is_frame_preserving @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Prims.l_Forall
      (U_succ @u1)
      (PulseCore.Heap.slprop @u1)
      (Tm_abs_e386b0e01fdb6ca18758017a239533db @u1 @x3 @x4 @x5 @x6)))
    :pattern ((PulseCore.Heap.is_frame_preserving @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid defn_equation_PulseCore.Heap.is_frame_preserving))
  :named defn_equation_PulseCore.Heap.is_frame_preserving))
; Equation for PulseCore.Heap.mem_equiv
;;; Fact-ids: Name PulseCore.Heap.mem_equiv; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(200,4-200,13); use=PulseCore.Heap.fst(200,4-200,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Heap.mem_equiv @u0 @x1 @x2)
     (Prims.l_and
      (Prims.eq2 U_zero Prims.nat (PulseCore.Heap.ctr @u0 @x1) (PulseCore.Heap.ctr @u0 @x2))
      (Prims.l_Forall U_zero Prims.nat (Tm_abs_7ae4b74ad2694204c5d0733b63d0a941 @u0 @x1 @x2))))
    :pattern ((PulseCore.Heap.mem_equiv @u0 @x1 @x2))
    :qid defn_equation_PulseCore.Heap.mem_equiv))
  :named defn_equation_PulseCore.Heap.mem_equiv))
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
; Equation for FStar.FunctionalExtensionality.feq
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,4-48,7); use=FStar.FunctionalExtensionality.fsti(48,4-48,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
     ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x2)
        ;; def=FStar.FunctionalExtensionality.fsti(48,90-48,100); use=FStar.FunctionalExtensionality.fsti(48,90-48,100)
        (= (ApplyTT @x4 @x6) (ApplyTT @x5 @x6)))
       :pattern ((ApplyTT @x4 @x6))
       :pattern ((ApplyTT @x5 @x6))
       :qid equation_FStar.FunctionalExtensionality.feq.1)))
    :pattern ((FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.FunctionalExtensionality.feq))
  :named equation_FStar.FunctionalExtensionality.feq))
; Equation for FStar.FunctionalExtensionality.is_restricted
;;; Fact-ids: Name FStar.FunctionalExtensionality.is_restricted; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(94,4-94,17); use=FStar.FunctionalExtensionality.fsti(94,4-94,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.FunctionalExtensionality.is_restricted @u0 @u1 @x2 @x3 @x4)
     (Prims.eq2
      (U_max @u1 @u0)
      (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)
      (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)
      @x4))
    :pattern ((FStar.FunctionalExtensionality.is_restricted @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.FunctionalExtensionality.is_restricted))
  :named equation_FStar.FunctionalExtensionality.is_restricted))
; Equation for FStar.FunctionalExtensionality.restricted_t
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,4-102,16); use=FStar.FunctionalExtensionality.fsti(102,4-102,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.FunctionalExtensionality.restricted_t @u0 @u1 @x2 @x3)
     (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3))
    :pattern ((FStar.FunctionalExtensionality.restricted_t @u0 @u1 @x2 @x3))
    :qid equation_FStar.FunctionalExtensionality.restricted_t))
  :named equation_FStar.FunctionalExtensionality.restricted_t))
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
; Equation for FStar.PCM.symrel
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,4-24,10); use=FStar.PCM.fst(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.PCM.symrel @u0 @x1) (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1))
    :pattern ((FStar.PCM.symrel @u0 @x1))
    :qid equation_FStar.PCM.symrel))
  :named equation_FStar.PCM.symrel))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.l_iff
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! ;; def=Prims.fst(190,4-190,9); use=Prims.fst(190,4-190,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.l_iff @x0 @x1) (Prims.l_and (Prims.l_imp @x0 @x1) (Prims.l_imp @x1 @x0)))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid equation_Prims.l_iff))
  :named equation_Prims.l_iff))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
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
; Equation for PulseCore.Heap.a_heap_prop
;;; Fact-ids: Name PulseCore.Heap.a_heap_prop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(153,4-153,15); use=PulseCore.Heap.fsti(153,4-153,15)
  (forall ((@u0 Universe))
   (! (= (PulseCore.Heap.a_heap_prop @u0) (Tm_refine_f12c85a454095668d79ddceb173771c5 @u0))
    :pattern ((PulseCore.Heap.a_heap_prop @u0))
    :qid equation_PulseCore.Heap.a_heap_prop))
  :named equation_PulseCore.Heap.a_heap_prop))
; Equation for PulseCore.Heap.action
;;; Fact-ids: Name PulseCore.Heap.action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(434,4-434,10); use=PulseCore.Heap.fsti(434,4-434,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (PulseCore.Heap.action @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_refine_5560cafeb842afd361005bcb9ebdfb63 @u0 @u1 @x4 @x3 @x5 @x2))
    :pattern ((PulseCore.Heap.action @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_PulseCore.Heap.action))
  :named equation_PulseCore.Heap.action))
; Equation for PulseCore.Heap.addr
;;; Fact-ids: Name PulseCore.Heap.addr; Namespace PulseCore.Heap
(assert
 (! (= PulseCore.Heap.addr Prims.nat) :named equation_PulseCore.Heap.addr))
; Equation for PulseCore.Heap.as_slprop
;;; Fact-ids: Name PulseCore.Heap.as_slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(314,4-314,13); use=PulseCore.Heap.fst(314,4-314,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Heap.as_slprop @u0 @x1)
     (FStar.FunctionalExtensionality.on_domain
      (U_succ @u0)
      U_zero
      (PulseCore.Heap.heap @u0)
      (Tm_abs_6a96268ccffe37b01d2a0ef727c30b51 @u0)
      @x1))
    :pattern ((PulseCore.Heap.as_slprop @u0 @x1))
    :qid equation_PulseCore.Heap.as_slprop))
  :named equation_PulseCore.Heap.as_slprop))
; Equation for PulseCore.Heap.contains_addr
;;; Fact-ids: Name PulseCore.Heap.contains_addr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(43,4-43,17); use=PulseCore.Heap.fst(43,4-43,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Heap.contains_addr @u0 @x1 @x2)
     (FStar.Pervasives.Native.uu___is_Some
      (U_succ @u0)
      (PulseCore.Heap.cell @u0)
      (PulseCore.Heap.select @u0 @x2 @x1)))
    :pattern ((PulseCore.Heap.contains_addr @u0 @x1 @x2))
    :qid equation_PulseCore.Heap.contains_addr))
  :named equation_PulseCore.Heap.contains_addr))
; Equation for PulseCore.Heap.ctr
;;; Fact-ids: Name PulseCore.Heap.ctr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(28,4-28,7); use=PulseCore.Heap.fst(28,4-28,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Heap.ctr @u0 @x1)
     (FStar.Seq.Base.length
      (U_succ @u0)
      (FStar.Pervasives.Native.option (U_succ @u0) (PulseCore.Heap.cell @u0))
      @x1))
    :pattern ((PulseCore.Heap.ctr @u0 @x1))
    :qid equation_PulseCore.Heap.ctr))
  :named equation_PulseCore.Heap.ctr))
; Equation for PulseCore.Heap.disjoint
;;; Fact-ids: Name PulseCore.Heap.disjoint; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(116,4-116,12); use=PulseCore.Heap.fst(116,4-116,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (PulseCore.Heap.disjoint @u0 @x1 @x2))
     ;; def=PulseCore.Heap.fst(118,4-118,35); use=PulseCore.Heap.fst(118,4-118,35)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 PulseCore.Heap.addr)
        ;; def=PulseCore.Heap.fst(118,14-118,35); use=PulseCore.Heap.fst(118,14-118,35)
        (Valid
         ;; def=PulseCore.Heap.fst(118,14-118,35); use=PulseCore.Heap.fst(118,14-118,35)
         (PulseCore.Heap.disjoint_addr @u0 @x1 @x2 @x3)))
       :qid equation_PulseCore.Heap.disjoint.1)))
    :pattern ((PulseCore.Heap.disjoint @u0 @x1 @x2))
    :qid equation_PulseCore.Heap.disjoint))
  :named equation_PulseCore.Heap.disjoint))
; Equation for PulseCore.Heap.disjoint_addr
;;; Fact-ids: Name PulseCore.Heap.disjoint_addr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(85,4-85,17); use=PulseCore.Heap.fst(85,4-85,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.Heap.disjoint_addr @u0 @x1 @x2 @x3)
     (let
       ((@lb4
         (FStar.Pervasives.Native.Mktuple2
          (U_succ @u0)
          (U_succ @u0)
          (FStar.Pervasives.Native.option (U_succ @u0) (PulseCore.Heap.cell @u0))
          (FStar.Pervasives.Native.option (U_succ @u0) (PulseCore.Heap.cell @u0))
          (PulseCore.Heap.select @u0 @x3 @x1)
          (PulseCore.Heap.select @u0 @x3 @x2))))
      (ite
       (and
        (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
        (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
       (PulseCore.Heap.disjoint_cells
        @u0
        (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
        (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
       (ite
        (and
         (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
         (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
        Prims.l_True
        (ite
         (and
          (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
          (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
         Prims.l_True
         (ite
          (and
           (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
           (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
          Prims.l_True
          Tm_unit))))))
    :pattern ((PulseCore.Heap.disjoint_addr @u0 @x1 @x2 @x3))
    :qid equation_PulseCore.Heap.disjoint_addr))
  :named equation_PulseCore.Heap.disjoint_addr))
; Equation for PulseCore.Heap.disjoint_cells
;;; Fact-ids: Name PulseCore.Heap.disjoint_cells; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(70,4-70,18); use=PulseCore.Heap.fst(70,4-70,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Heap.disjoint_cells @u0 @x1 @x2)
     (let ((@lb3 @x1))
      (let ((@lb4 @x2))
       (Prims.l_and
        (Prims.l_and
         (Prims.eq2
          (U_succ @u0)
          (Tm_type @u0)
          (PulseCore.Heap.Ref_@a @lb3)
          (PulseCore.Heap.Ref_@a @lb4))
         (Prims.eq2
          @u0
          (FStar.PCM.pcm @u0 (PulseCore.Heap.Ref_@a @lb3))
          (PulseCore.Heap.Ref_@p @lb3)
          (PulseCore.Heap.Ref_@p @lb4)))
        (FStar.PCM.composable
         @u0
         (PulseCore.Heap.Ref_@a @lb3)
         (PulseCore.Heap.Ref_@p @lb3)
         (PulseCore.Heap.Ref_@v @lb3)
         (PulseCore.Heap.Ref_@v @lb4))))))
    :pattern ((PulseCore.Heap.disjoint_cells @u0 @x1 @x2))
    :qid equation_PulseCore.Heap.disjoint_cells))
  :named equation_PulseCore.Heap.disjoint_cells))
; Equation for PulseCore.Heap.equiv
;;; Fact-ids: Name PulseCore.Heap.equiv; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(196,4-196,9); use=PulseCore.Heap.fsti(196,4-196,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (PulseCore.Heap.equiv @u0 @x1 @x2))
     ;; def=PulseCore.Heap.fsti(197,2-197,40); use=PulseCore.Heap.fsti(197,2-197,40)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 (PulseCore.Heap.heap @u0))
        ;; def=PulseCore.Heap.fsti(197,12-197,40); use=PulseCore.Heap.fsti(197,12-197,40)
        (iff
         ;; def=PulseCore.Heap.fsti(197,12-197,23); use=PulseCore.Heap.fsti(197,12-197,23)
         (Valid
          ;; def=PulseCore.Heap.fsti(197,12-197,23); use=PulseCore.Heap.fsti(197,12-197,23)
          (PulseCore.Heap.interp @u0 @x1 @x3))
         ;; def=PulseCore.Heap.fsti(197,29-197,40); use=PulseCore.Heap.fsti(197,29-197,40)
         (Valid
          ;; def=PulseCore.Heap.fsti(197,29-197,40); use=PulseCore.Heap.fsti(197,29-197,40)
          (PulseCore.Heap.interp @u0 @x2 @x3))))
       :qid equation_PulseCore.Heap.equiv.1)))
    :pattern ((PulseCore.Heap.equiv @u0 @x1 @x2))
    :qid equation_PulseCore.Heap.equiv))
  :named equation_PulseCore.Heap.equiv))
; Equation for PulseCore.Heap.frame_related_heaps
;;; Fact-ids: Name PulseCore.Heap.frame_related_heaps; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(442,4-442,23); use=PulseCore.Heap.fsti(442,4-442,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (Valid (PulseCore.Heap.frame_related_heaps @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     ;; def=PulseCore.Heap.fsti(443,2-445,35); use=PulseCore.Heap.fsti(443,2-445,35)
     (implies
      ;; def=PulseCore.Heap.fsti(443,2-443,30); use=PulseCore.Heap.fsti(443,2-443,30)
      (Valid
       ;; def=PulseCore.Heap.fsti(443,2-443,30); use=PulseCore.Heap.fsti(443,2-443,30)
       (PulseCore.Heap.interp @u0 (PulseCore.Heap.star @u0 @x3 @x5) @x1))
      ;; def=PulseCore.Heap.fsti(444,2-445,35); use=PulseCore.Heap.fsti(444,2-445,35)
      (and
       ;; def=PulseCore.Heap.fsti(444,2-444,30); use=PulseCore.Heap.fsti(444,2-444,30)
       (Valid
        ;; def=PulseCore.Heap.fsti(444,2-444,30); use=PulseCore.Heap.fsti(444,2-444,30)
        (PulseCore.Heap.interp @u0 (PulseCore.Heap.star @u0 @x4 @x5) @x2))
       ;; def=PulseCore.Heap.fsti(411,2-411,22); use=PulseCore.Heap.fsti(445,2-445,22)
       (implies
        ;; def=PulseCore.Heap.fsti(409,30-409,35); use=PulseCore.Heap.fsti(445,2-445,22)
        (BoxBool_proj_0 @x6)
        ;; def=PulseCore.Heap.fsti(411,13-411,21); use=PulseCore.Heap.fsti(445,2-445,22)
        (= @x1 @x2)))))
    :pattern ((PulseCore.Heap.frame_related_heaps @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_PulseCore.Heap.frame_related_heaps))
  :named equation_PulseCore.Heap.frame_related_heaps))
; Equation for PulseCore.Heap.full_cell
;;; Fact-ids: Name PulseCore.Heap.full_cell; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(715,4-715,13); use=PulseCore.Heap.fst(715,4-715,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.Heap.full_cell @u0 @x1)
     (let ((@lb2 @x1))
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) (PulseCore.Heap.Ref_@a @lb2))
        (PulseCore.Heap.Ref_@p @lb2))
       (PulseCore.Heap.Ref_@v @lb2))))
    :pattern ((PulseCore.Heap.full_cell @u0 @x1))
    :qid equation_PulseCore.Heap.full_cell))
  :named equation_PulseCore.Heap.full_cell))
; Equation for PulseCore.Heap.full_heap
;;; Fact-ids: Name PulseCore.Heap.full_heap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(385,4-385,13); use=PulseCore.Heap.fsti(385,4-385,13)
  (forall ((@u0 Universe))
   (! (= (PulseCore.Heap.full_heap @u0) (Tm_refine_269edae4cc25f2bd50f7b4f690174694 @u0))
    :pattern ((PulseCore.Heap.full_heap @u0))
    :qid equation_PulseCore.Heap.full_heap))
  :named equation_PulseCore.Heap.full_heap))
; Equation for PulseCore.Heap.full_heap_pred
;;; Fact-ids: Name PulseCore.Heap.full_heap_pred; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(719,4-719,18); use=PulseCore.Heap.fst(719,4-719,18)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Valid (PulseCore.Heap.full_heap_pred @u0 @x1))
     ;; def=PulseCore.Heap.fst(720,2-720,61); use=PulseCore.Heap.fst(720,2-720,61)
     (forall ((@x2 Term))
      (! (implies
        (and
         (HasType @x2 (Tm_refine_4cd10bd9030a21782d7ce798a4b9456e @u0 @x1))
         ;; def=PulseCore.Heap.fst(720,12-720,29); use=PulseCore.Heap.fst(720,12-720,29)
         (BoxBool_proj_0 (PulseCore.Heap.contains_addr @u0 @x1 @x2)))
        ;; def=PulseCore.Heap.fst(720,34-720,61); use=PulseCore.Heap.fst(720,34-720,61)
        (Valid
         ;; def=PulseCore.Heap.fst(720,34-720,61); use=PulseCore.Heap.fst(720,34-720,61)
         (PulseCore.Heap.full_cell @u0 (PulseCore.Heap.select_addr @u0 @x1 @x2))))
       :qid equation_PulseCore.Heap.full_heap_pred.1)))
    :pattern ((PulseCore.Heap.full_heap_pred @u0 @x1))
    :qid equation_PulseCore.Heap.full_heap_pred))
  :named equation_PulseCore.Heap.full_heap_pred))
; Equation for PulseCore.Heap.full_hheap
;;; Fact-ids: Name PulseCore.Heap.full_hheap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(387,4-387,14); use=PulseCore.Heap.fsti(387,4-387,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.Heap.full_hheap @u0 @x1) (Tm_refine_1879502cd153d2bb8838cf8e6baccd33 @u0 @x1))
    :pattern ((PulseCore.Heap.full_hheap @u0 @x1))
    :qid equation_PulseCore.Heap.full_hheap))
  :named equation_PulseCore.Heap.full_hheap))
; Equation for PulseCore.Heap.heap
;;; Fact-ids: Name PulseCore.Heap.heap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(25,5-25,9); use=PulseCore.Heap.fst(25,5-25,9)
  (forall ((@u0 Universe))
   (! (=
     (PulseCore.Heap.heap @u0)
     (FStar.Seq.Base.seq
      (U_succ @u0)
      (FStar.Pervasives.Native.option (U_succ @u0) (PulseCore.Heap.cell @u0))))
    :pattern ((PulseCore.Heap.heap @u0))
    :qid equation_PulseCore.Heap.heap))
  :named equation_PulseCore.Heap.heap))
; Equation for PulseCore.Heap.heap_prop_is_affine
;;; Fact-ids: Name PulseCore.Heap.heap_prop_is_affine; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(147,4-147,23); use=PulseCore.Heap.fsti(147,4-147,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Valid (PulseCore.Heap.heap_prop_is_affine @u0 @x1))
     ;; def=PulseCore.Heap.fsti(148,2-148,69); use=PulseCore.Heap.fsti(148,2-148,69)
     (forall ((@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x2 (PulseCore.Heap.heap @u0))
         (HasType @x3 (PulseCore.Heap.heap @u0))
         ;; def=PulseCore.Heap.fsti(148,28-148,32); use=PulseCore.Heap.fsti(148,28-148,32)
         (Valid
          ;; def=PulseCore.Heap.fsti(148,28-148,32); use=PulseCore.Heap.fsti(148,28-148,32)
          (ApplyTT @x1 @x2))
         ;; def=PulseCore.Heap.fsti(148,36-148,50); use=PulseCore.Heap.fsti(148,36-148,50)
         (Valid
          ;; def=PulseCore.Heap.fsti(148,36-148,50); use=PulseCore.Heap.fsti(148,36-148,50)
          (PulseCore.Heap.disjoint @u0 @x2 @x3)))
        ;; def=PulseCore.Heap.fsti(148,55-148,69); use=PulseCore.Heap.fsti(148,55-148,69)
        (Valid
         ;; def=PulseCore.Heap.fsti(148,55-148,69); use=PulseCore.Heap.fsti(148,55-148,69)
         (ApplyTT @x1 (PulseCore.Heap.join @u0 @x2 @x3))))
       :qid equation_PulseCore.Heap.heap_prop_is_affine.1)))
    :pattern ((PulseCore.Heap.heap_prop_is_affine @u0 @x1))
    :qid equation_PulseCore.Heap.heap_prop_is_affine))
  :named equation_PulseCore.Heap.heap_prop_is_affine))
; Equation for PulseCore.Heap.hheap
;;; Fact-ids: Name PulseCore.Heap.hheap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(190,4-190,9); use=PulseCore.Heap.fsti(190,4-190,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.Heap.hheap @u0 @x1) (Tm_refine_1b732c4beb09d56c1bc21f3669392fe2 @u0 @x1))
    :pattern ((PulseCore.Heap.hheap @u0 @x1))
    :qid equation_PulseCore.Heap.hheap))
  :named equation_PulseCore.Heap.hheap))
; Equation for PulseCore.Heap.interp
;;; Fact-ids: Name PulseCore.Heap.interp; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(310,4-310,10); use=PulseCore.Heap.fst(310,4-310,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.Heap.interp @u0 @x1 @x2) (ApplyTT @x1 @x2))
    :pattern ((PulseCore.Heap.interp @u0 @x1 @x2))
    :qid equation_PulseCore.Heap.interp))
  :named equation_PulseCore.Heap.interp))
; Equation for PulseCore.Heap.is_frame_preserving
;;; Fact-ids: Name PulseCore.Heap.is_frame_preserving; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(420,4-420,23); use=PulseCore.Heap.fsti(420,4-420,23)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (Valid (PulseCore.Heap.is_frame_preserving @u0 @u1 @x2 @x3 @x4 @x5 @x6))
     ;; def=PulseCore.Heap.fsti(427,2-431,40); use=PulseCore.Heap.fsti(427,2-431,40)
     (forall ((@x7 Term) (@x8 Term))
      (! (implies
        (and
         (HasType @x7 (PulseCore.Heap.slprop @u1))
         (HasType @x8 (PulseCore.Heap.full_hheap @u1 (PulseCore.Heap.star @u1 @x3 @x7))))
        (let ((@lb9 (ApplyTT @x6 @x8)))
         ;; def=PulseCore.Heap.fsti(430,6-431,39); use=PulseCore.Heap.fsti(430,6-431,39)
         (and
          ;; def=PulseCore.Heap.fsti(430,6-430,36); use=PulseCore.Heap.fsti(430,6-430,36)
          (Valid
           ;; def=PulseCore.Heap.fsti(430,6-430,36); use=PulseCore.Heap.fsti(430,6-430,36)
           (PulseCore.Heap.interp
            @u1
            (PulseCore.Heap.star @u1 (ApplyTT @x4 (Prims.Mkdtuple2_@_1 @lb9)) @x7)
            (Prims.Mkdtuple2_@_2 @lb9)))
          ;; def=PulseCore.Heap.fsti(411,2-411,22); use=PulseCore.Heap.fsti(431,6-431,26)
          (implies
           ;; def=PulseCore.Heap.fsti(409,30-409,35); use=PulseCore.Heap.fsti(431,6-431,26)
           (BoxBool_proj_0 @x5)
           ;; def=PulseCore.Heap.fsti(411,13-411,21); use=PulseCore.Heap.fsti(431,6-431,26)
           (= @x8 (Prims.Mkdtuple2_@_2 @lb9))))))
       :qid equation_PulseCore.Heap.is_frame_preserving.1)))
    :pattern ((PulseCore.Heap.is_frame_preserving @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_PulseCore.Heap.is_frame_preserving))
  :named equation_PulseCore.Heap.is_frame_preserving))
; Equation for PulseCore.Heap.join_cells
;;; Fact-ids: Name PulseCore.Heap.join_cells; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(133,4-133,14); use=PulseCore.Heap.fst(133,4-133,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Heap.join_cells @u0 @x1 @x2)
     (let ((@lb3 @x1))
      (let ((@lb4 @x2))
       (PulseCore.Heap.Ref
        @u0
        (PulseCore.Heap.Ref_@a @lb3)
        (PulseCore.Heap.Ref_@p @lb3)
        (FStar.PCM.op
         @u0
         (PulseCore.Heap.Ref_@a @lb3)
         (PulseCore.Heap.Ref_@p @lb3)
         (PulseCore.Heap.Ref_@v @lb3)
         (PulseCore.Heap.Ref_@v @lb4))))))
    :pattern ((PulseCore.Heap.join_cells @u0 @x1 @x2))
    :qid equation_PulseCore.Heap.join_cells))
  :named equation_PulseCore.Heap.join_cells))
; Equation for PulseCore.Heap.max
;;; Fact-ids: Name PulseCore.Heap.max; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(34,4-34,7); use=PulseCore.Heap.fsti(34,4-34,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.Heap.max @x0 @x1)
     (let ((@lb2 (Prims.op_GreaterThanOrEqual @x0 @x1))) (ite (= @lb2 (BoxBool true)) @x0 @x1)))
    :pattern ((PulseCore.Heap.max @x0 @x1))
    :qid equation_PulseCore.Heap.max))
  :named equation_PulseCore.Heap.max))
; Equation for PulseCore.Heap.mem_equiv
;;; Fact-ids: Name PulseCore.Heap.mem_equiv; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(200,4-200,13); use=PulseCore.Heap.fst(200,4-200,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (PulseCore.Heap.mem_equiv @u0 @x1 @x2))
     ;; def=PulseCore.Heap.fst(201,2-201,58); use=PulseCore.Heap.fst(201,2-201,58)
     (and
      ;; def=PulseCore.Heap.fst(201,2-201,18); use=PulseCore.Heap.fst(201,2-201,18)
      (= (PulseCore.Heap.ctr @u0 @x1) (PulseCore.Heap.ctr @u0 @x2))
      ;; def=PulseCore.Heap.fst(201,22-201,58); use=PulseCore.Heap.fst(201,22-201,58)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 Prims.nat)
         ;; def=PulseCore.Heap.fst(201,32-201,58); use=PulseCore.Heap.fst(201,32-201,58)
         (= (PulseCore.Heap.select @u0 @x3 @x1) (PulseCore.Heap.select @u0 @x3 @x2)))
        :qid equation_PulseCore.Heap.mem_equiv.1))))
    :pattern ((PulseCore.Heap.mem_equiv @u0 @x1 @x2))
    :qid equation_PulseCore.Heap.mem_equiv))
  :named equation_PulseCore.Heap.mem_equiv))
; Equation for PulseCore.Heap.pre_action
;;; Fact-ids: Name PulseCore.Heap.pre_action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(394,4-394,14); use=PulseCore.Heap.fsti(394,4-394,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Heap.pre_action @u0 @u1 @x2 @x3 @x4)
     (Tm_arrow_8cd2461ae5329a7c6c5b3d8988cb33ac @u0 @x2 @u1 @x3 @x4))
    :pattern ((PulseCore.Heap.pre_action @u0 @u1 @x2 @x3 @x4))
    :qid equation_PulseCore.Heap.pre_action))
  :named equation_PulseCore.Heap.pre_action))
; Equation for PulseCore.Heap.select_addr
;;; Fact-ids: Name PulseCore.Heap.select_addr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(52,4-52,15); use=PulseCore.Heap.fst(52,4-52,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Heap.select_addr @u0 @x1 @x2)
     (FStar.Pervasives.Native.__proj__Some__item__v
      (U_succ @u0)
      (PulseCore.Heap.cell @u0)
      (PulseCore.Heap.select @u0 @x2 @x1)))
    :pattern ((PulseCore.Heap.select_addr @u0 @x1 @x2))
    :qid equation_PulseCore.Heap.select_addr))
  :named equation_PulseCore.Heap.select_addr))
; Equation for PulseCore.Heap.slprop
;;; Fact-ids: Name PulseCore.Heap.slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(306,4-306,10); use=PulseCore.Heap.fst(306,4-306,10)
  (forall ((@u0 Universe))
   (! (= (PulseCore.Heap.slprop @u0) (Tm_refine_98377f503f1cdeb250279da090599530 @u0))
    :pattern ((PulseCore.Heap.slprop @u0))
    :qid equation_PulseCore.Heap.slprop))
  :named equation_PulseCore.Heap.slprop))
; Equation for PulseCore.Heap.star
;;; Fact-ids: Name PulseCore.Heap.star; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(385,4-385,8); use=PulseCore.Heap.fst(385,4-385,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Heap.star @u0 @x1 @x2)
     (PulseCore.Heap.as_slprop @u0 (Tm_abs_c2fc6a29c3e574c45ed07f751607e4a9 @u0 @x1 @x2)))
    :pattern ((PulseCore.Heap.star @u0 @x1 @x2))
    :qid equation_PulseCore.Heap.star))
  :named equation_PulseCore.Heap.star))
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
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 258 (Term_constr_id (Prims.dtuple2@tok @u0 @u1)))
    :pattern ((Prims.dtuple2@tok @u0 @u1))
    :qid fresh_token_Prims.dtuple2@tok))
  :named fresh_token_Prims.dtuple2@tok))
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
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Prims.dtuple2 @u2 @u3 @x4 @x5))
     (and
      (is-Prims.Mkdtuple2 @x1)
      (= @u2 (Prims.Mkdtuple2_@0 @x1))
      (= @u3 (Prims.Mkdtuple2_@1 @x1))
      (= @x4 (Prims.Mkdtuple2_@a @x1))
      (= @x5 (Prims.Mkdtuple2_@b @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Prims.dtuple2 @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_Prims.dtuple2))
  :named fuel_guarded_inversion_Prims.dtuple2))
; inversion axiom
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(40,5-40,9); use=PulseCore.Heap.fsti(40,5-40,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (PulseCore.Heap.cell @u2))
     (and (is-PulseCore.Heap.Ref @x1) (= @u2 (PulseCore.Heap.Ref_@0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (PulseCore.Heap.cell @u2)))
    :qid fuel_guarded_inversion_PulseCore.Heap.cell))
  :named fuel_guarded_inversion_PulseCore.Heap.cell))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; function token typing
;;; Fact-ids: Name PulseCore.Heap.a_heap_prop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(153,4-153,15); use=PulseCore.Heap.fsti(153,4-153,15)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.a_heap_prop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.a_heap_prop @u0))
    :qid function_token_typing_PulseCore.Heap.a_heap_prop))
  :named function_token_typing_PulseCore.Heap.a_heap_prop))
; function token typing
;;; Fact-ids: Name PulseCore.Heap.addr; Namespace PulseCore.Heap
(assert
 (! (HasType PulseCore.Heap.addr (Tm_type U_zero)) :named function_token_typing_PulseCore.Heap.addr))
; function token typing
;;; Fact-ids: Name PulseCore.Heap.full_heap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(385,4-385,13); use=PulseCore.Heap.fsti(385,4-385,13)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.full_heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.full_heap @u0))
    :qid function_token_typing_PulseCore.Heap.full_heap))
  :named function_token_typing_PulseCore.Heap.full_heap))
; function token typing
;;; Fact-ids: Name PulseCore.Heap.heap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(25,5-25,9); use=PulseCore.Heap.fst(25,5-25,9)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.heap @u0))
    :qid function_token_typing_PulseCore.Heap.heap))
  :named function_token_typing_PulseCore.Heap.heap))
; function token typing
;;; Fact-ids: Name PulseCore.Heap.slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(306,4-306,10); use=PulseCore.Heap.fst(306,4-306,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.slprop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.slprop @u0))
    :qid function_token_typing_PulseCore.Heap.slprop))
  :named function_token_typing_PulseCore.Heap.slprop))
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
; haseq for Tm_refine_1879502cd153d2bb8838cf8e6baccd33
;;; Fact-ids: Name PulseCore.Heap.full_hheap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(387,20-387,51); use=PulseCore.Heap.fsti(387,20-387,51)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ @u0) (Tm_refine_1879502cd153d2bb8838cf8e6baccd33 @u0 @x1)))
     (Valid (Prims.hasEq (U_succ @u0) (PulseCore.Heap.hheap @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq (U_succ @u0) (Tm_refine_1879502cd153d2bb8838cf8e6baccd33 @u0 @x1))))
    :qid haseqTm_refine_1879502cd153d2bb8838cf8e6baccd33))
  :named haseqTm_refine_1879502cd153d2bb8838cf8e6baccd33))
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
; haseq for Tm_refine_4cd10bd9030a21782d7ce798a4b9456e
;;; Fact-ids: Name PulseCore.Heap.select_addr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(52,25-52,52); use=PulseCore.Heap.fst(52,25-52,52)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4cd10bd9030a21782d7ce798a4b9456e @u0 @x1)))
     (Valid (Prims.hasEq U_zero PulseCore.Heap.addr)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4cd10bd9030a21782d7ce798a4b9456e @u0 @x1))))
    :qid haseqTm_refine_4cd10bd9030a21782d7ce798a4b9456e))
  :named haseqTm_refine_4cd10bd9030a21782d7ce798a4b9456e))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_5560cafeb842afd361005bcb9ebdfb63
;;; Fact-ids: Name PulseCore.Heap.action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(436,2-436,54); use=PulseCore.Heap.fsti(436,2-436,54)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max (U_succ @u0) @u1)
       (Tm_refine_5560cafeb842afd361005bcb9ebdfb63 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq (U_max (U_succ @u0) @u1) (PulseCore.Heap.pre_action @u0 @u1 @x3 @x2 @x4))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max (U_succ @u0) @u1)
        (Tm_refine_5560cafeb842afd361005bcb9ebdfb63 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_5560cafeb842afd361005bcb9ebdfb63))
  :named haseqTm_refine_5560cafeb842afd361005bcb9ebdfb63))
; haseq for Tm_refine_98377f503f1cdeb250279da090599530
;;; Fact-ids: Name PulseCore.Heap.slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(306,13-306,56); use=PulseCore.Heap.fst(306,13-306,56)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.hasEq (U_max (U_succ @u0) U_zero) (Tm_refine_98377f503f1cdeb250279da090599530 @u0)))
     (Valid
      (Prims.hasEq
       (U_max (U_succ @u0) U_zero)
       (FStar.FunctionalExtensionality.restricted_t
        (U_succ @u0)
        U_zero
        (PulseCore.Heap.heap @u0)
        (Tm_abs_6a96268ccffe37b01d2a0ef727c30b51 @u0)))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max (U_succ @u0) U_zero) (Tm_refine_98377f503f1cdeb250279da090599530 @u0))))
    :qid haseqTm_refine_98377f503f1cdeb250279da090599530))
  :named haseqTm_refine_98377f503f1cdeb250279da090599530))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_a94de11175d00fdbbdf07b37c09f231c
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,46-102,78); use=FStar.FunctionalExtensionality.fsti(102,46-102,78)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u1 @u0) (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3)))
     (Valid
      (Prims.hasEq (U_max @u1 @u0) (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u1 @u0) (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3))))
    :qid haseqTm_refine_a94de11175d00fdbbdf07b37c09f231c))
  :named haseqTm_refine_a94de11175d00fdbbdf07b37c09f231c))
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
; haseq for Tm_refine_f12c85a454095668d79ddceb173771c5
;;; Fact-ids: Name PulseCore.Heap.a_heap_prop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(153,18-153,60); use=PulseCore.Heap.fsti(153,18-153,60)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_succ @u0) (Tm_refine_f12c85a454095668d79ddceb173771c5 @u0)))
     (Valid (Prims.hasEq (U_succ @u0) (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u0))))
    :pattern ((Valid (Prims.hasEq (U_succ @u0) (Tm_refine_f12c85a454095668d79ddceb173771c5 @u0))))
    :qid haseqTm_refine_f12c85a454095668d79ddceb173771c5))
  :named haseqTm_refine_f12c85a454095668d79ddceb173771c5))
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
; interpretation_Tm_abs_0403302e7773b69e99d2d6ab98534dee
;;; Fact-ids: Name PulseCore.Heap.is_frame_preserving; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(427,29-431,40); use=PulseCore.Heap.fsti(427,29-431,40)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_0403302e7773b69e99d2d6ab98534dee @u1 @x2 @x3 @x4 @x5 @x6) @x0)
     (let ((@lb7 (ApplyTT @x6 @x0)))
      (Prims.l_and
       (PulseCore.Heap.interp
        @u1
        (PulseCore.Heap.star @u1 (ApplyTT @x4 (Prims.Mkdtuple2_@_1 @lb7)) @x3)
        (Prims.Mkdtuple2_@_2 @lb7))
       (Prims.l_imp
        (Prims.b2t @x5)
        (Prims.eq2 (U_succ @u1) (PulseCore.Heap.full_heap @u1) @x0 (Prims.Mkdtuple2_@_2 @lb7))))))
    :pattern ((ApplyTT (Tm_abs_0403302e7773b69e99d2d6ab98534dee @u1 @x2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_0403302e7773b69e99d2d6ab98534dee))
  :named interpretation_Tm_abs_0403302e7773b69e99d2d6ab98534dee))
; interpretation_Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae
;;; Fact-ids: Name PulseCore.Heap.heap_prop_is_affine; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(148,9-148,69); use=PulseCore.Heap.fsti(148,9-148,69)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae @u1 @x2) @x0)
     (Prims.l_Forall
      (U_succ @u1)
      (PulseCore.Heap.heap @u1)
      (Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3 @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae @u1 @x2) @x0))
    :qid interpretation_Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae))
  :named interpretation_Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae))
; interpretation_Tm_abs_39d1a0b31ce58bc393c82ba27178c396
;;; Fact-ids: Name PulseCore.Heap.full_heap_pred; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(720,2-720,61); use=PulseCore.Heap.fst(720,2-720,61)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_39d1a0b31ce58bc393c82ba27178c396 @u1 @x2) @x0)
     (Prims.l_imp
      (Prims.b2t (PulseCore.Heap.contains_addr @u1 @x2 @x0))
      (PulseCore.Heap.full_cell @u1 (PulseCore.Heap.select_addr @u1 @x2 @x0))))
    :pattern ((ApplyTT (Tm_abs_39d1a0b31ce58bc393c82ba27178c396 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_39d1a0b31ce58bc393c82ba27178c396))
  :named interpretation_Tm_abs_39d1a0b31ce58bc393c82ba27178c396))
; interpretation_Tm_abs_520c1999e88cc0354a39b631f422ea87
;;; Fact-ids: Name PulseCore.Heap.disjoint; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(118,4-118,35); use=PulseCore.Heap.fst(118,4-118,35)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_520c1999e88cc0354a39b631f422ea87 @u1 @x2 @x3) @x0)
     (PulseCore.Heap.disjoint_addr @u1 @x2 @x3 @x0))
    :pattern ((ApplyTT (Tm_abs_520c1999e88cc0354a39b631f422ea87 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_520c1999e88cc0354a39b631f422ea87))
  :named interpretation_Tm_abs_520c1999e88cc0354a39b631f422ea87))
; interpretation_Tm_abs_57011c67b0df6a4b0efffe9cc92c079a
;;; Fact-ids: Name PulseCore.Heap.star; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(386,37-390,20); use=PulseCore.Heap.fst(386,37-390,20)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_57011c67b0df6a4b0efffe9cc92c079a @u1 @x2 @x3 @x4 @x5) @x0)
     (Prims.l_and
      (Prims.l_and
       (Prims.l_and
        (PulseCore.Heap.disjoint @u1 @x2 @x0)
        (Prims.eq2 (U_succ @u1) (PulseCore.Heap.heap @u1) @x3 (PulseCore.Heap.join @u1 @x2 @x0)))
       (PulseCore.Heap.interp @u1 @x4 @x2))
      (PulseCore.Heap.interp @u1 @x5 @x0)))
    :pattern ((ApplyTT (Tm_abs_57011c67b0df6a4b0efffe9cc92c079a @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_57011c67b0df6a4b0efffe9cc92c079a))
  :named interpretation_Tm_abs_57011c67b0df6a4b0efffe9cc92c079a))
; interpretation_Tm_abs_6a96268ccffe37b01d2a0ef727c30b51
;;; Fact-ids: Name PulseCore.Heap.slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.Heap.fst(306,21-306,24)
  (forall ((@x0 Term) (@u1 Universe))
   (! (= (ApplyTT (Tm_abs_6a96268ccffe37b01d2a0ef727c30b51 @u1) @x0) Prims.prop)
    :pattern ((ApplyTT (Tm_abs_6a96268ccffe37b01d2a0ef727c30b51 @u1) @x0))
    :qid interpretation_Tm_abs_6a96268ccffe37b01d2a0ef727c30b51))
  :named interpretation_Tm_abs_6a96268ccffe37b01d2a0ef727c30b51))
; interpretation_Tm_abs_7ae4b74ad2694204c5d0733b63d0a941
;;; Fact-ids: Name PulseCore.Heap.mem_equiv; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(201,22-201,58); use=PulseCore.Heap.fst(201,22-201,58)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_7ae4b74ad2694204c5d0733b63d0a941 @u1 @x2 @x3) @x0)
     (Prims.eq2
      (U_succ @u1)
      (FStar.Pervasives.Native.option (U_succ @u1) (PulseCore.Heap.cell @u1))
      (PulseCore.Heap.select @u1 @x0 @x2)
      (PulseCore.Heap.select @u1 @x0 @x3)))
    :pattern ((ApplyTT (Tm_abs_7ae4b74ad2694204c5d0733b63d0a941 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_7ae4b74ad2694204c5d0733b63d0a941))
  :named interpretation_Tm_abs_7ae4b74ad2694204c5d0733b63d0a941))
; interpretation_Tm_abs_9de60329f3d7ead1ddfa855c57c11ade
;;; Fact-ids: Name PulseCore.Heap.star; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(386,37-390,20); use=PulseCore.Heap.fst(386,37-390,20)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_9de60329f3d7ead1ddfa855c57c11ade @u1 @x2 @x3 @x4) @x0)
     (Prims.l_Exists
      (U_succ @u1)
      (PulseCore.Heap.heap @u1)
      (Tm_abs_57011c67b0df6a4b0efffe9cc92c079a @u1 @x0 @x2 @x3 @x4)))
    :pattern ((ApplyTT (Tm_abs_9de60329f3d7ead1ddfa855c57c11ade @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_9de60329f3d7ead1ddfa855c57c11ade))
  :named interpretation_Tm_abs_9de60329f3d7ead1ddfa855c57c11ade))
; interpretation_Tm_abs_a75cec2915107c0935a4203c94bd84c7
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x1 @u2 @u3 @x4 @x5 @x6) @x0)
     (Prims.eq2 @u3 (ApplyTT @x4 @x0) (ApplyTT @x5 @x0) (ApplyTT @x6 @x0)))
    :pattern ((ApplyTT (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x1 @u2 @u3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_a75cec2915107c0935a4203c94bd84c7))
  :named interpretation_Tm_abs_a75cec2915107c0935a4203c94bd84c7))
; interpretation_Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3
;;; Fact-ids: Name PulseCore.Heap.heap_prop_is_affine; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(148,9-148,69); use=PulseCore.Heap.fsti(148,9-148,69)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3 @u1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.l_and (ApplyTT @x2 @x3) (PulseCore.Heap.disjoint @u1 @x3 @x0))
      (ApplyTT @x2 (PulseCore.Heap.join @u1 @x3 @x0))))
    :pattern ((ApplyTT (Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3))
  :named interpretation_Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3))
; interpretation_Tm_abs_c2fc6a29c3e574c45ed07f751607e4a9
;;; Fact-ids: Name PulseCore.Heap.star; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(386,30-390,20); use=PulseCore.Heap.fst(386,30-390,20)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_c2fc6a29c3e574c45ed07f751607e4a9 @u1 @x2 @x3) @x0)
     (Prims.l_Exists
      (U_succ @u1)
      (PulseCore.Heap.heap @u1)
      (Tm_abs_9de60329f3d7ead1ddfa855c57c11ade @u1 @x0 @x2 @x3)))
    :pattern ((ApplyTT (Tm_abs_c2fc6a29c3e574c45ed07f751607e4a9 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_c2fc6a29c3e574c45ed07f751607e4a9))
  :named interpretation_Tm_abs_c2fc6a29c3e574c45ed07f751607e4a9))
; interpretation_Tm_abs_d953a3405f1683da0c7c32990e0291d8
;;; Fact-ids: Name PulseCore.Heap.pre_action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(397,27-397,45); use=PulseCore.Heap.fsti(397,27-397,45)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d953a3405f1683da0c7c32990e0291d8 @x1 @u2 @u3 @x4) @x0)
     (PulseCore.Heap.full_hheap @u2 (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_d953a3405f1683da0c7c32990e0291d8 @x1 @u2 @u3 @x4) @x0))
    :qid interpretation_Tm_abs_d953a3405f1683da0c7c32990e0291d8))
  :named interpretation_Tm_abs_d953a3405f1683da0c7c32990e0291d8))
; interpretation_Tm_abs_e386b0e01fdb6ca18758017a239533db
;;; Fact-ids: Name PulseCore.Heap.is_frame_preserving; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(427,29-431,40); use=PulseCore.Heap.fsti(427,29-431,40)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_e386b0e01fdb6ca18758017a239533db @u1 @x2 @x3 @x4 @x5) @x0)
     (Prims.l_Forall
      (U_succ @u1)
      (PulseCore.Heap.full_hheap @u1 (PulseCore.Heap.star @u1 @x2 @x0))
      (Tm_abs_0403302e7773b69e99d2d6ab98534dee @u1 @x2 @x0 @x3 @x4 @x5)))
    :pattern ((ApplyTT (Tm_abs_e386b0e01fdb6ca18758017a239533db @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_e386b0e01fdb6ca18758017a239533db))
  :named interpretation_Tm_abs_e386b0e01fdb6ca18758017a239533db))
; interpretation_Tm_abs_f1b265c5e7e3ac8d2a222642fc09296f
;;; Fact-ids: Name PulseCore.Heap.equiv; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(197,2-197,40); use=PulseCore.Heap.fsti(197,2-197,40)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_f1b265c5e7e3ac8d2a222642fc09296f @u1 @x2 @x3) @x0)
     (Prims.l_iff (PulseCore.Heap.interp @u1 @x2 @x0) (PulseCore.Heap.interp @u1 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_f1b265c5e7e3ac8d2a222642fc09296f @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_f1b265c5e7e3ac8d2a222642fc09296f))
  :named interpretation_Tm_abs_f1b265c5e7e3ac8d2a222642fc09296f))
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
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! (and
   ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (Prims.dtuple2@tok @u0 @u1))
     :pattern ((Prims.dtuple2@tok @u0 @u1))
     :qid kinding_Prims.dtuple2@tok))
   ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2))
     :qid kinding_Prims.dtuple2@tok.1))
   ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x2 (Tm_type @u0))
       (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0)))
      (HasType (Prims.dtuple2 @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((Prims.dtuple2 @u0 @u1 @x2 @x3))
     :qid kinding_Prims.dtuple2@tok.2)))
  :named kinding_Prims.dtuple2@tok))
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(40,5-40,9); use=PulseCore.Heap.fsti(40,5-40,9)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.cell @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.cell @u0))
    :qid kinding_PulseCore.Heap.cell@tok))
  :named kinding_PulseCore.Heap.cell@tok))
; kinding_Tm_arrow_0ef7e23917f1728df7914782b4b55db1
;;; Fact-ids: Name PulseCore.Heap.pre_action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(395,16-395,17); use=PulseCore.Heap.fsti(397,21-397,45)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_0ef7e23917f1728df7914782b4b55db1 @x0 @u1 @u2)
     (Tm_type (U_max @u2 (U_succ (U_succ @u1)))))
    :pattern
     ((HasType
       (Tm_arrow_0ef7e23917f1728df7914782b4b55db1 @x0 @u1 @u2)
       (Tm_type (U_max @u2 (U_succ (U_succ @u1))))))
    :qid kinding_Tm_arrow_0ef7e23917f1728df7914782b4b55db1))
  :named kinding_Tm_arrow_0ef7e23917f1728df7914782b4b55db1))
; kinding_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6
;;; Fact-ids: Name FStar.Seq.Properties.found; Namespace FStar.Seq.Properties
(assert
 (! (HasType Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6 (Tm_type U_zero))
  :named kinding_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
; kinding_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
; kinding_Tm_arrow_3a7e6f6db8399252bf2b918b64d38832
;;; Fact-ids: Name PulseCore.Heap.is_frame_preserving; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(427,33-427,61); use=PulseCore.Heap.fsti(427,29-427,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_3a7e6f6db8399252bf2b918b64d38832 @u0 @x1 @x2) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_arrow_3a7e6f6db8399252bf2b918b64d38832 @u0 @x1 @x2) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_3a7e6f6db8399252bf2b918b64d38832))
  :named kinding_Tm_arrow_3a7e6f6db8399252bf2b918b64d38832))
; kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
  :named kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
; kinding_Tm_arrow_505f8adb466dc430d209c7de298af914
;;; Fact-ids: Name FStar.FunctionalExtensionality.arrow; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(41,11-41,56); use=FStar.FunctionalExtensionality.fsti(41,42-41,56)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_505f8adb466dc430d209c7de298af914 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_505f8adb466dc430d209c7de298af914 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_505f8adb466dc430d209c7de298af914))
  :named kinding_Tm_arrow_505f8adb466dc430d209c7de298af914))
; kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,18-65,27); use=FStar.PCM.fst(63,4-65,27)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
  :named kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
; kinding_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,14-471,42); use=Prims.fst(471,28-471,42)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 @u1 @u2)
     (Tm_type (U_max @u2 (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 @u1 @u2)
       (Tm_type (U_max @u2 (U_succ @u1)))))
    :qid kinding_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
  :named kinding_Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa))
; kinding_Tm_arrow_6e9d76b9dcc3aa97cdda046b1588303d
;;; Fact-ids: Name PulseCore.Heap.disjoint; Namespace PulseCore.Heap
(assert
 (! (HasType Tm_arrow_6e9d76b9dcc3aa97cdda046b1588303d (Tm_type U_zero))
  :named kinding_Tm_arrow_6e9d76b9dcc3aa97cdda046b1588303d))
; kinding_Tm_arrow_73d5d5d80a01c15d2b4305fde17fdb59
;;; Fact-ids: Name PulseCore.Heap.slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(306,16-306,20); use=PulseCore.Heap.fst(306,16-306,24)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_73d5d5d80a01c15d2b4305fde17fdb59 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_73d5d5d80a01c15d2b4305fde17fdb59 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_73d5d5d80a01c15d2b4305fde17fdb59))
  :named kinding_Tm_arrow_73d5d5d80a01c15d2b4305fde17fdb59))
; kinding_Tm_arrow_89c3c0ec52f454f058805668bfef6aed
;;; Fact-ids: Name PulseCore.Heap.heap_prop_is_affine; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(147,27-147,43); use=PulseCore.Heap.fsti(147,27-147,43)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_89c3c0ec52f454f058805668bfef6aed))
  :named kinding_Tm_arrow_89c3c0ec52f454f058805668bfef6aed))
; kinding_Tm_arrow_8cd2461ae5329a7c6c5b3d8988cb33ac
;;; Fact-ids: Name PulseCore.Heap.pre_action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(397,4-397,45); use=PulseCore.Heap.fsti(397,4-397,45)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_arrow_8cd2461ae5329a7c6c5b3d8988cb33ac @u0 @x1 @u2 @x3 @x4)
     (Tm_type (U_max @u2 (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_8cd2461ae5329a7c6c5b3d8988cb33ac @u0 @x1 @u2 @x3 @x4)
       (Tm_type (U_max @u2 (U_succ @u0)))))
    :qid kinding_Tm_arrow_8cd2461ae5329a7c6c5b3d8988cb33ac))
  :named kinding_Tm_arrow_8cd2461ae5329a7c6c5b3d8988cb33ac))
; kinding_Tm_arrow_a5cbe5181bb8f515567703c925741af6
;;; Fact-ids: Name PulseCore.Heap.full_heap_pred; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(52,26-52,50); use=PulseCore.Heap.fst(720,9-720,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_a5cbe5181bb8f515567703c925741af6 @u0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_a5cbe5181bb8f515567703c925741af6 @u0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_a5cbe5181bb8f515567703c925741af6))
  :named kinding_Tm_arrow_a5cbe5181bb8f515567703c925741af6))
; kinding_Tm_arrow_ada200d99071a6efc8d933c91b58b623
;;; Fact-ids: Name PulseCore.Heap.h_exists_body; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(398,20-399,39); use=PulseCore.Heap.fst(399,24-399,39)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_ada200d99071a6efc8d933c91b58b623 @x0 @u1 @u2)
     (Tm_type (U_max (U_succ @u1) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_ada200d99071a6efc8d933c91b58b623 @x0 @u1 @u2)
       (Tm_type (U_max (U_succ @u1) @u2))))
    :qid kinding_Tm_arrow_ada200d99071a6efc8d933c91b58b623))
  :named kinding_Tm_arrow_ada200d99071a6efc8d933c91b58b623))
; kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
  :named kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
; kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275))
  :named kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275))
; kinding_Tm_arrow_d1141e7ff956ae2b992be6a4e23f49b2
;;; Fact-ids: Name PulseCore.Heap.is_frame_preserving; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(427,17-427,27); use=PulseCore.Heap.fsti(427,9-427,28)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_d1141e7ff956ae2b992be6a4e23f49b2 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_d1141e7ff956ae2b992be6a4e23f49b2 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_d1141e7ff956ae2b992be6a4e23f49b2))
  :named kinding_Tm_arrow_d1141e7ff956ae2b992be6a4e23f49b2))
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
; <==> interpretation
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (iff (Valid @x0) (Valid @x1)) (Valid (Prims.l_iff @x0 @x1)))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid l_iff-interp))
  :named l_iff-interp))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.Heap.equiv; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(197,2-197,40); use=PulseCore.Heap.fsti(197,2-197,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       (U_succ @u0)
       (PulseCore.Heap.heap @u0)
       (Tm_abs_f1b265c5e7e3ac8d2a222642fc09296f @u0 @x1 @x2)))
     ;; def=PulseCore.Heap.fsti(197,2-197,40); use=PulseCore.Heap.fsti(197,2-197,40)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 (PulseCore.Heap.heap @u0))
        ;; def=PulseCore.Heap.fsti(197,12-197,40); use=PulseCore.Heap.fsti(197,12-197,40)
        (iff
         ;; def=PulseCore.Heap.fsti(197,12-197,23); use=PulseCore.Heap.fsti(197,12-197,23)
         (Valid
          ;; def=PulseCore.Heap.fsti(197,12-197,23); use=PulseCore.Heap.fsti(197,12-197,23)
          (PulseCore.Heap.interp @u0 @x1 @x3))
         ;; def=PulseCore.Heap.fsti(197,29-197,40); use=PulseCore.Heap.fsti(197,29-197,40)
         (Valid
          ;; def=PulseCore.Heap.fsti(197,29-197,40); use=PulseCore.Heap.fsti(197,29-197,40)
          (PulseCore.Heap.interp @u0 @x2 @x3))))
       :qid l_quant_interp_058bf98e35e30d441bca79b230e0ee51.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        (U_succ @u0)
        (PulseCore.Heap.heap @u0)
        (Tm_abs_f1b265c5e7e3ac8d2a222642fc09296f @u0 @x1 @x2))))
    :qid l_quant_interp_058bf98e35e30d441bca79b230e0ee51))
  :named l_quant_interp_058bf98e35e30d441bca79b230e0ee51))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.Heap.is_frame_preserving; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(427,2-431,40); use=PulseCore.Heap.fsti(427,2-431,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       (U_succ @u0)
       (PulseCore.Heap.slprop @u0)
       (Tm_abs_e386b0e01fdb6ca18758017a239533db @u0 @x1 @x2 @x3 @x4)))
     ;; def=PulseCore.Heap.fsti(427,2-431,40); use=PulseCore.Heap.fsti(427,2-431,40)
     (forall ((@x5 Term) (@x6 Term))
      (! (implies
        (and
         (HasType @x5 (PulseCore.Heap.slprop @u0))
         (HasType @x6 (PulseCore.Heap.full_hheap @u0 (PulseCore.Heap.star @u0 @x1 @x5))))
        (let ((@lb7 (ApplyTT @x4 @x6)))
         ;; def=PulseCore.Heap.fsti(430,6-431,39); use=PulseCore.Heap.fsti(430,6-431,39)
         (and
          ;; def=PulseCore.Heap.fsti(430,6-430,36); use=PulseCore.Heap.fsti(430,6-430,36)
          (Valid
           ;; def=PulseCore.Heap.fsti(430,6-430,36); use=PulseCore.Heap.fsti(430,6-430,36)
           (PulseCore.Heap.interp
            @u0
            (PulseCore.Heap.star @u0 (ApplyTT @x2 (Prims.Mkdtuple2_@_1 @lb7)) @x5)
            (Prims.Mkdtuple2_@_2 @lb7)))
          ;; def=PulseCore.Heap.fsti(411,2-411,22); use=PulseCore.Heap.fsti(431,6-431,26)
          (implies
           ;; def=PulseCore.Heap.fsti(409,30-409,35); use=PulseCore.Heap.fsti(431,6-431,26)
           (BoxBool_proj_0 @x3)
           ;; def=PulseCore.Heap.fsti(411,13-411,21); use=PulseCore.Heap.fsti(431,6-431,26)
           (= @x6 (Prims.Mkdtuple2_@_2 @lb7))))))
       :qid l_quant_interp_2c14e3f25ebc8a6607508806c251160f.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        (U_succ @u0)
        (PulseCore.Heap.slprop @u0)
        (Tm_abs_e386b0e01fdb6ca18758017a239533db @u0 @x1 @x2 @x3 @x4))))
    :qid l_quant_interp_2c14e3f25ebc8a6607508806c251160f))
  :named l_quant_interp_2c14e3f25ebc8a6607508806c251160f))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.Heap.heap_prop_is_affine; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(148,2-148,69); use=PulseCore.Heap.fsti(148,2-148,69)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       (U_succ @u0)
       (PulseCore.Heap.heap @u0)
       (Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae @u0 @x1)))
     ;; def=PulseCore.Heap.fsti(148,2-148,69); use=PulseCore.Heap.fsti(148,2-148,69)
     (forall ((@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x2 (PulseCore.Heap.heap @u0))
         (HasType @x3 (PulseCore.Heap.heap @u0))
         ;; def=PulseCore.Heap.fsti(148,28-148,32); use=PulseCore.Heap.fsti(148,28-148,32)
         (Valid
          ;; def=PulseCore.Heap.fsti(148,28-148,32); use=PulseCore.Heap.fsti(148,28-148,32)
          (ApplyTT @x1 @x2))
         ;; def=PulseCore.Heap.fsti(148,36-148,50); use=PulseCore.Heap.fsti(148,36-148,50)
         (Valid
          ;; def=PulseCore.Heap.fsti(148,36-148,50); use=PulseCore.Heap.fsti(148,36-148,50)
          (PulseCore.Heap.disjoint @u0 @x2 @x3)))
        ;; def=PulseCore.Heap.fsti(148,55-148,69); use=PulseCore.Heap.fsti(148,55-148,69)
        (Valid
         ;; def=PulseCore.Heap.fsti(148,55-148,69); use=PulseCore.Heap.fsti(148,55-148,69)
         (ApplyTT @x1 (PulseCore.Heap.join @u0 @x2 @x3))))
       :qid l_quant_interp_3bbaab99f9696b2e59b3d50741551906.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        (U_succ @u0)
        (PulseCore.Heap.heap @u0)
        (Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae @u0 @x1))))
    :qid l_quant_interp_3bbaab99f9696b2e59b3d50741551906))
  :named l_quant_interp_3bbaab99f9696b2e59b3d50741551906))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.Heap.full_heap_pred; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(720,2-720,61); use=PulseCore.Heap.fst(720,2-720,61)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (Tm_refine_4cd10bd9030a21782d7ce798a4b9456e @u0 @x1)
       (Tm_abs_39d1a0b31ce58bc393c82ba27178c396 @u0 @x1)))
     ;; def=PulseCore.Heap.fst(720,2-720,61); use=PulseCore.Heap.fst(720,2-720,61)
     (forall ((@x2 Term))
      (! (implies
        (and
         (HasType @x2 (Tm_refine_4cd10bd9030a21782d7ce798a4b9456e @u0 @x1))
         ;; def=PulseCore.Heap.fst(720,12-720,29); use=PulseCore.Heap.fst(720,12-720,29)
         (BoxBool_proj_0 (PulseCore.Heap.contains_addr @u0 @x1 @x2)))
        ;; def=PulseCore.Heap.fst(720,34-720,61); use=PulseCore.Heap.fst(720,34-720,61)
        (Valid
         ;; def=PulseCore.Heap.fst(720,34-720,61); use=PulseCore.Heap.fst(720,34-720,61)
         (PulseCore.Heap.full_cell @u0 (PulseCore.Heap.select_addr @u0 @x1 @x2))))
       :qid l_quant_interp_6771eaca5332bd5f9853da92021c5cce.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (Tm_refine_4cd10bd9030a21782d7ce798a4b9456e @u0 @x1)
        (Tm_abs_39d1a0b31ce58bc393c82ba27178c396 @u0 @x1))))
    :qid l_quant_interp_6771eaca5332bd5f9853da92021c5cce))
  :named l_quant_interp_6771eaca5332bd5f9853da92021c5cce))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.Heap.star; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(386,30-390,20); use=PulseCore.Heap.fst(386,30-390,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.l_Exists
       (U_succ @u0)
       (PulseCore.Heap.heap @u0)
       (Tm_abs_9de60329f3d7ead1ddfa855c57c11ade @u0 @x1 @x2 @x3)))
     ;; def=PulseCore.Heap.fst(386,30-390,20); use=PulseCore.Heap.fst(386,30-390,20)
     (exists ((@x4 Term) (@x5 Term))
      (! (and
        (HasType @x4 (PulseCore.Heap.heap @u0))
        (HasType @x5 (PulseCore.Heap.heap @u0))
        ;; def=PulseCore.Heap.fst(387,8-387,24); use=PulseCore.Heap.fst(387,8-387,24)
        (Valid
         ;; def=PulseCore.Heap.fst(387,8-387,24); use=PulseCore.Heap.fst(387,8-387,24)
         (PulseCore.Heap.disjoint @u0 @x4 @x5))
        ;; def=PulseCore.Heap.fst(388,8-388,23); use=PulseCore.Heap.fst(388,8-388,23)
        (= @x1 (PulseCore.Heap.join @u0 @x4 @x5))
        ;; def=PulseCore.Heap.fst(389,8-389,20); use=PulseCore.Heap.fst(389,8-389,20)
        (Valid
         ;; def=PulseCore.Heap.fst(389,8-389,20); use=PulseCore.Heap.fst(389,8-389,20)
         (PulseCore.Heap.interp @u0 @x2 @x4))
        ;; def=PulseCore.Heap.fst(390,8-390,20); use=PulseCore.Heap.fst(390,8-390,20)
        (Valid
         ;; def=PulseCore.Heap.fst(390,8-390,20); use=PulseCore.Heap.fst(390,8-390,20)
         (PulseCore.Heap.interp @u0 @x3 @x5)))
       :qid l_quant_interp_7ee6512d7e36bc6c92c5bc00728f6ff4.1)))
    :pattern
     ((Valid
       (Prims.l_Exists
        (U_succ @u0)
        (PulseCore.Heap.heap @u0)
        (Tm_abs_9de60329f3d7ead1ddfa855c57c11ade @u0 @x1 @x2 @x3))))
    :qid l_quant_interp_7ee6512d7e36bc6c92c5bc00728f6ff4))
  :named l_quant_interp_7ee6512d7e36bc6c92c5bc00728f6ff4))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.Heap.mem_equiv; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(201,22-201,58); use=PulseCore.Heap.fst(201,22-201,58)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero Prims.nat (Tm_abs_7ae4b74ad2694204c5d0733b63d0a941 @u0 @x1 @x2)))
     ;; def=PulseCore.Heap.fst(201,22-201,58); use=PulseCore.Heap.fst(201,22-201,58)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 Prims.nat)
        ;; def=PulseCore.Heap.fst(201,32-201,58); use=PulseCore.Heap.fst(201,32-201,58)
        (= (PulseCore.Heap.select @u0 @x3 @x1) (PulseCore.Heap.select @u0 @x3 @x2)))
       :qid l_quant_interp_b9677725b7082ffaa492b763ca1ccbee.1)))
    :pattern
     ((Valid (Prims.l_Forall U_zero Prims.nat (Tm_abs_7ae4b74ad2694204c5d0733b63d0a941 @u0 @x1 @x2))))
    :qid l_quant_interp_b9677725b7082ffaa492b763ca1ccbee))
  :named l_quant_interp_b9677725b7082ffaa492b763ca1ccbee))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.l_Forall @u0 @x1 (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x1 @u0 @u2 @x3 @x4 @x5)))
     ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x1)
        ;; def=FStar.FunctionalExtensionality.fsti(48,90-48,100); use=FStar.FunctionalExtensionality.fsti(48,90-48,100)
        (= (ApplyTT @x4 @x6) (ApplyTT @x5 @x6)))
       :pattern ((ApplyTT @x4 @x6))
       :pattern ((ApplyTT @x5 @x6))
       :qid l_quant_interp_c0211bcd945ae3d133dc3b3c96eb9f97.1)))
    :pattern
     ((Valid
       (Prims.l_Forall @u0 @x1 (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x1 @u0 @u2 @x3 @x4 @x5))))
    :qid l_quant_interp_c0211bcd945ae3d133dc3b3c96eb9f97))
  :named l_quant_interp_c0211bcd945ae3d133dc3b3c96eb9f97))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.Heap.disjoint; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(118,4-118,35); use=PulseCore.Heap.fst(118,4-118,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       PulseCore.Heap.addr
       (Tm_abs_520c1999e88cc0354a39b631f422ea87 @u0 @x1 @x2)))
     ;; def=PulseCore.Heap.fst(118,4-118,35); use=PulseCore.Heap.fst(118,4-118,35)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 PulseCore.Heap.addr)
        ;; def=PulseCore.Heap.fst(118,14-118,35); use=PulseCore.Heap.fst(118,14-118,35)
        (Valid
         ;; def=PulseCore.Heap.fst(118,14-118,35); use=PulseCore.Heap.fst(118,14-118,35)
         (PulseCore.Heap.disjoint_addr @u0 @x1 @x2 @x3)))
       :qid l_quant_interp_c931598590415ba08ce0c45afdc5a290.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        PulseCore.Heap.addr
        (Tm_abs_520c1999e88cc0354a39b631f422ea87 @u0 @x1 @x2))))
    :qid l_quant_interp_c931598590415ba08ce0c45afdc5a290))
  :named l_quant_interp_c931598590415ba08ce0c45afdc5a290))
; Lemma: FStar.FunctionalExtensionality.extensionality
;;; Fact-ids: Name FStar.FunctionalExtensionality.extensionality; Namespace FStar.FunctionalExtensionality
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1))
      (HasType @x5 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     ;; def=FStar.FunctionalExtensionality.fsti(133,21-133,72); use=FStar.FunctionalExtensionality.fsti(133,21-133,72)
     (iff
      ;; def=FStar.FunctionalExtensionality.fsti(133,22-133,35); use=FStar.FunctionalExtensionality.fsti(133,22-133,35)
      (Valid
       ;; def=FStar.FunctionalExtensionality.fsti(133,22-133,35); use=FStar.FunctionalExtensionality.fsti(133,22-133,35)
       (FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
      ;; def=FStar.FunctionalExtensionality.fsti(133,41-133,71); use=FStar.FunctionalExtensionality.fsti(133,41-133,71)
      (=
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x5))))
    :pattern ((FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.FunctionalExtensionality.extensionality))
  :named lemma_FStar.FunctionalExtensionality.extensionality))
; Lemma: FStar.FunctionalExtensionality.feq_on_domain
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq_on_domain; Namespace FStar.FunctionalExtensionality
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     ;; def=FStar.FunctionalExtensionality.fsti(80,12-80,35); use=FStar.FunctionalExtensionality.fsti(80,12-80,35)
     (Valid
      ;; def=FStar.FunctionalExtensionality.fsti(80,12-80,35); use=FStar.FunctionalExtensionality.fsti(80,12-80,35)
      (FStar.FunctionalExtensionality.feq
       @u0
       @u1
       @x2
       @x3
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)
       @x4)))
    :pattern ((FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4))
    :qid lemma_FStar.FunctionalExtensionality.feq_on_domain))
  :named lemma_FStar.FunctionalExtensionality.feq_on_domain))
; Lemma: FStar.FunctionalExtensionality.idempotence_on_domain
;;; Fact-ids: Name FStar.FunctionalExtensionality.idempotence_on_domain; Namespace FStar.FunctionalExtensionality
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     ;; def=FStar.FunctionalExtensionality.fsti(84,12-84,58); use=FStar.FunctionalExtensionality.fsti(84,12-84,58)
     (=
      (FStar.FunctionalExtensionality.on_domain
       @u0
       @u1
       @x2
       @x3
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4))
      (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)))
    :pattern
     ((FStar.FunctionalExtensionality.on_domain
       @u0
       @u1
       @x2
       @x3
       (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)))
    :qid lemma_FStar.FunctionalExtensionality.idempotence_on_domain))
  :named lemma_FStar.FunctionalExtensionality.idempotence_on_domain))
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
; Lemma: PulseCore.Heap.ctr_join_def
;;; Fact-ids: Name PulseCore.Heap.ctr_join_def; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.Heap.heap @u0))
      (HasType @x2 (Tm_refine_8e674d733943b7a0a4e1fd1da53454ca @u0 @x1)))
     ;; def=PulseCore.Heap.fst(149,31-149,74); use=PulseCore.Heap.fst(149,31-149,74)
     (=
      (PulseCore.Heap.ctr @u0 (PulseCore.Heap.join @u0 @x1 @x2))
      (PulseCore.Heap.max (PulseCore.Heap.ctr @u0 @x1) (PulseCore.Heap.ctr @u0 @x2))))
    :pattern ((PulseCore.Heap.ctr @u0 (PulseCore.Heap.join @u0 @x1 @x2)))
    :qid lemma_PulseCore.Heap.ctr_join_def))
  :named lemma_PulseCore.Heap.ctr_join_def))
; Lemma: PulseCore.Heap.disjoint_join'
;;; Fact-ids: Name PulseCore.Heap.disjoint_join'; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.Heap.heap @u0))
      (HasType @x2 (PulseCore.Heap.heap @u0))
      (HasType @x3 (PulseCore.Heap.heap @u0))
      ;; def=PulseCore.Heap.fst(177,20-177,34); use=PulseCore.Heap.fst(177,20-177,34)
      (Valid
       ;; def=PulseCore.Heap.fst(177,20-177,34); use=PulseCore.Heap.fst(177,20-177,34)
       (PulseCore.Heap.disjoint @u0 @x2 @x3))
      ;; def=PulseCore.Heap.fst(178,20-178,44); use=PulseCore.Heap.fst(178,20-178,44)
      (Valid
       ;; def=PulseCore.Heap.fst(178,20-178,44); use=PulseCore.Heap.fst(178,20-178,44)
       (PulseCore.Heap.disjoint @u0 @x1 (PulseCore.Heap.join @u0 @x2 @x3))))
     ;; def=PulseCore.Heap.fst(179,20-179,62); use=PulseCore.Heap.fst(179,20-179,62)
     (and
      ;; def=PulseCore.Heap.fst(179,20-179,34); use=PulseCore.Heap.fst(179,20-179,34)
      (Valid
       ;; def=PulseCore.Heap.fst(179,20-179,34); use=PulseCore.Heap.fst(179,20-179,34)
       (PulseCore.Heap.disjoint @u0 @x1 @x2))
      ;; def=PulseCore.Heap.fst(179,38-179,62); use=PulseCore.Heap.fst(179,38-179,62)
      (Valid
       ;; def=PulseCore.Heap.fst(179,38-179,62); use=PulseCore.Heap.fst(179,38-179,62)
       (PulseCore.Heap.disjoint @u0 (PulseCore.Heap.join @u0 @x1 @x2) @x3))))
    :pattern ((PulseCore.Heap.disjoint @u0 (PulseCore.Heap.join @u0 @x1 @x2) @x3))
    :qid lemma_PulseCore.Heap.disjoint_join_))
  :named lemma_PulseCore.Heap.disjoint_join_))
; Lemma: PulseCore.Heap.disjoint_sym
;;; Fact-ids: Name PulseCore.Heap.disjoint_sym; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap.heap @u0)) (HasType @x2 (PulseCore.Heap.heap @u0)))
     ;; def=PulseCore.Heap.fsti(95,10-95,46); use=PulseCore.Heap.fst(122,4-122,16)
     (iff
      ;; def=PulseCore.Heap.fsti(95,11-95,25); use=PulseCore.Heap.fst(122,4-122,16)
      (Valid
       ;; def=PulseCore.Heap.fsti(95,11-95,25); use=PulseCore.Heap.fst(122,4-122,16)
       (PulseCore.Heap.disjoint @u0 @x1 @x2))
      ;; def=PulseCore.Heap.fsti(95,31-95,45); use=PulseCore.Heap.fst(122,4-122,16)
      (Valid
       ;; def=PulseCore.Heap.fsti(95,31-95,45); use=PulseCore.Heap.fst(122,4-122,16)
       (PulseCore.Heap.disjoint @u0 @x2 @x1))))
    :pattern ((PulseCore.Heap.disjoint @u0 @x1 @x2))
    :qid lemma_PulseCore.Heap.disjoint_sym))
  :named lemma_PulseCore.Heap.disjoint_sym))
; Lemma: PulseCore.Heap.join_associative2
;;; Fact-ids: Name PulseCore.Heap.join_associative2; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.Heap.heap @u0))
      (HasType @x2 (PulseCore.Heap.heap @u0))
      (HasType @x3 (PulseCore.Heap.heap @u0))
      ;; def=PulseCore.Heap.fst(285,6-285,20); use=PulseCore.Heap.fst(285,6-285,20)
      (Valid
       ;; def=PulseCore.Heap.fst(285,6-285,20); use=PulseCore.Heap.fst(285,6-285,20)
       (PulseCore.Heap.disjoint @u0 @x1 @x2))
      ;; def=PulseCore.Heap.fst(286,6-286,30); use=PulseCore.Heap.fst(286,6-286,30)
      (Valid
       ;; def=PulseCore.Heap.fst(286,6-286,30); use=PulseCore.Heap.fst(286,6-286,30)
       (PulseCore.Heap.disjoint @u0 (PulseCore.Heap.join @u0 @x1 @x2) @x3)))
     ;; def=PulseCore.Heap.fst(288,6-290,59); use=PulseCore.Heap.fst(288,6-290,59)
     (and
      ;; def=PulseCore.Heap.fst(288,6-288,20); use=PulseCore.Heap.fst(288,6-288,20)
      (Valid
       ;; def=PulseCore.Heap.fst(288,6-288,20); use=PulseCore.Heap.fst(288,6-288,20)
       (PulseCore.Heap.disjoint @u0 @x2 @x3))
      ;; def=PulseCore.Heap.fst(289,6-289,30); use=PulseCore.Heap.fst(289,6-289,30)
      (Valid
       ;; def=PulseCore.Heap.fst(289,6-289,30); use=PulseCore.Heap.fst(289,6-289,30)
       (PulseCore.Heap.disjoint @u0 @x1 (PulseCore.Heap.join @u0 @x2 @x3)))
      ;; def=PulseCore.Heap.fst(290,6-290,59); use=PulseCore.Heap.fst(290,6-290,59)
      (Valid
       ;; def=PulseCore.Heap.fst(290,6-290,59); use=PulseCore.Heap.fst(290,6-290,59)
       (PulseCore.Heap.mem_equiv
        @u0
        (PulseCore.Heap.join @u0 @x1 (PulseCore.Heap.join @u0 @x2 @x3))
        (PulseCore.Heap.join @u0 (PulseCore.Heap.join @u0 @x1 @x2) @x3)))))
    :pattern ((PulseCore.Heap.join @u0 (PulseCore.Heap.join @u0 @x1 @x2) @x3))
    :qid lemma_PulseCore.Heap.join_associative2))
  :named lemma_PulseCore.Heap.join_associative2))
; Lemma: PulseCore.Heap.join_associative'
;;; Fact-ids: Name PulseCore.Heap.join_associative'; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.Heap.heap @u0))
      (HasType @x2 (PulseCore.Heap.heap @u0))
      (HasType @x3 (PulseCore.Heap.heap @u0))
      ;; def=PulseCore.Heap.fst(257,6-257,20); use=PulseCore.Heap.fst(257,6-257,20)
      (Valid
       ;; def=PulseCore.Heap.fst(257,6-257,20); use=PulseCore.Heap.fst(257,6-257,20)
       (PulseCore.Heap.disjoint @u0 @x2 @x3))
      ;; def=PulseCore.Heap.fst(258,6-258,30); use=PulseCore.Heap.fst(258,6-258,30)
      (Valid
       ;; def=PulseCore.Heap.fst(258,6-258,30); use=PulseCore.Heap.fst(258,6-258,30)
       (PulseCore.Heap.disjoint @u0 @x1 (PulseCore.Heap.join @u0 @x2 @x3))))
     ;; def=PulseCore.Heap.fst(261,7-261,60); use=PulseCore.Heap.fst(261,7-261,60)
     (Valid
      ;; def=PulseCore.Heap.fst(261,7-261,60); use=PulseCore.Heap.fst(261,7-261,60)
      (PulseCore.Heap.mem_equiv
       @u0
       (PulseCore.Heap.join @u0 @x1 (PulseCore.Heap.join @u0 @x2 @x3))
       (PulseCore.Heap.join @u0 (PulseCore.Heap.join @u0 @x1 @x2) @x3))))
    :pattern ((PulseCore.Heap.join @u0 @x1 (PulseCore.Heap.join @u0 @x2 @x3)))
    :pattern ((PulseCore.Heap.join @u0 (PulseCore.Heap.join @u0 @x1 @x2) @x3))
    :qid lemma_PulseCore.Heap.join_associative_))
  :named lemma_PulseCore.Heap.join_associative_))
; Lemma: PulseCore.Heap.join_cells_commutative
;;; Fact-ids: Name PulseCore.Heap.join_cells_commutative; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.Heap.cell @u0))
      (HasType @x2 (Tm_refine_d19534a0bb80160c41d95f9649f0003f @u0 @x1)))
     ;; def=PulseCore.Heap.fst(213,37-213,73); use=PulseCore.Heap.fst(213,37-213,73)
     (= (PulseCore.Heap.join_cells @u0 @x1 @x2) (PulseCore.Heap.join_cells @u0 @x2 @x1)))
    :pattern ((PulseCore.Heap.join_cells @u0 @x1 @x2))
    :qid lemma_PulseCore.Heap.join_cells_commutative))
  :named lemma_PulseCore.Heap.join_cells_commutative))
; Lemma: PulseCore.Heap.join_commutative'
;;; Fact-ids: Name PulseCore.Heap.join_commutative'; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.Heap.heap @u0))
      (HasType @x2 (PulseCore.Heap.heap @u0))
      ;; def=PulseCore.Heap.fst(222,6-222,20); use=PulseCore.Heap.fst(222,6-222,20)
      (Valid
       ;; def=PulseCore.Heap.fst(222,6-222,20); use=PulseCore.Heap.fst(222,6-222,20)
       (PulseCore.Heap.disjoint @u0 @x1 @x2)))
     ;; def=PulseCore.Heap.fst(224,6-224,39); use=PulseCore.Heap.fst(224,6-224,39)
     (Valid
      ;; def=PulseCore.Heap.fst(224,6-224,39); use=PulseCore.Heap.fst(224,6-224,39)
      (PulseCore.Heap.mem_equiv
       @u0
       (PulseCore.Heap.join @u0 @x1 @x2)
       (PulseCore.Heap.join @u0 @x2 @x1))))
    :pattern ((PulseCore.Heap.join @u0 @x1 @x2))
    :qid lemma_PulseCore.Heap.join_commutative_))
  :named lemma_PulseCore.Heap.join_commutative_))
; Lemma: PulseCore.Heap.mem_equiv_eq
;;; Fact-ids: Name PulseCore.Heap.mem_equiv_eq; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.Heap.heap @u0))
      (HasType @x2 (PulseCore.Heap.heap @u0))
      ;; def=PulseCore.Heap.fst(206,6-206,23); use=PulseCore.Heap.fst(206,6-206,23)
      (Valid
       ;; def=PulseCore.Heap.fst(206,6-206,23); use=PulseCore.Heap.fst(206,6-206,23)
       (PulseCore.Heap.mem_equiv @u0 @x1 @x2)))
     ;; def=PulseCore.Heap.fst(208,6-208,14); use=PulseCore.Heap.fst(208,6-208,14)
     (= @x1 @x2))
    :pattern ((PulseCore.Heap.mem_equiv @u0 @x1 @x2))
    :qid lemma_PulseCore.Heap.mem_equiv_eq))
  :named lemma_PulseCore.Heap.mem_equiv_eq))
; Lemma: PulseCore.Heap.select_join_def
;;; Fact-ids: Name PulseCore.Heap.select_join_def; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.nat)
      (HasType @x2 (PulseCore.Heap.heap @u0))
      (HasType @x3 (Tm_refine_8e674d733943b7a0a4e1fd1da53454ca @u0 @x2)))
     ;; def=PulseCore.Heap.fst(153,10-159,33); use=PulseCore.Heap.fst(153,10-159,33)
     (=
      (PulseCore.Heap.select @u0 @x1 (PulseCore.Heap.join @u0 @x2 @x3))
      (let
        ((@lb4
          (FStar.Pervasives.Native.Mktuple2
           (U_succ @u0)
           (U_succ @u0)
           (FStar.Pervasives.Native.option (U_succ @u0) (PulseCore.Heap.cell @u0))
           (FStar.Pervasives.Native.option (U_succ @u0) (PulseCore.Heap.cell @u0))
           (PulseCore.Heap.select @u0 @x1 @x2)
           (PulseCore.Heap.select @u0 @x1 @x3))))
       (ite
        (and
         (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
         (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
        (FStar.Pervasives.Native.None (U_succ @u0) (PulseCore.Heap.cell @u0))
        (ite
         (and
          (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
          (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
         (FStar.Pervasives.Native.Some
          (U_succ @u0)
          (PulseCore.Heap.cell @u0)
          (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
         (ite
          (and
           (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
           (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
          (FStar.Pervasives.Native.Some
           (U_succ @u0)
           (PulseCore.Heap.cell @u0)
           (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
          (ite
           (and
            (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
            (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
           (FStar.Pervasives.Native.Some
            (U_succ @u0)
            (PulseCore.Heap.cell @u0)
            (PulseCore.Heap.join_cells
             @u0
             (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
             (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
           Tm_unit)))))))
    :pattern ((PulseCore.Heap.select @u0 @x1 (PulseCore.Heap.join @u0 @x2 @x3)))
    :qid lemma_PulseCore.Heap.select_join_def))
  :named lemma_PulseCore.Heap.select_join_def))
; Lemma: PulseCore.Heap.select_some
;;; Fact-ids: Name PulseCore.Heap.select_some; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 Tm_refine_542f9d4f129664613f2483a6c88bc7c2)
      (HasType @x2 (PulseCore.Heap.heap @u0))
      ;; def=PulseCore.Heap.fst(48,20-48,38); use=PulseCore.Heap.fst(48,20-48,38)
      (BoxBool_proj_0
       (FStar.Pervasives.Native.uu___is_Some
        (U_succ @u0)
        (PulseCore.Heap.cell @u0)
        (PulseCore.Heap.select @u0 @x1 @x2))))
     ;; def=PulseCore.Heap.fst(48,49-48,79); use=PulseCore.Heap.fst(48,49-48,79)
     (and
      ;; def=PulseCore.Heap.fst(48,49-48,66); use=PulseCore.Heap.fst(48,49-48,66)
      (BoxBool_proj_0 (PulseCore.Heap.contains_addr @u0 @x2 @x1))
      ;; def=PulseCore.Heap.fst(48,70-48,79); use=PulseCore.Heap.fst(48,70-48,79)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (PulseCore.Heap.ctr @u0 @x2)))))
    :pattern ((PulseCore.Heap.select @u0 @x1 @x2))
    :qid lemma_PulseCore.Heap.select_some))
  :named lemma_PulseCore.Heap.select_some))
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
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__p; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(70,2-70,3); use=FStar.PCM.fst(70,2-70,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2) (FStar.PCM.Mkpcm_@p @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@p))
  :named proj_equation_FStar.PCM.Mkpcm_@p))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2) (FStar.PCM.Mkpcm_@refine @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@refine))
  :named proj_equation_FStar.PCM.Mkpcm_@refine))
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
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@0 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @u0)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@0))
  :named projection_inverse_Prims.Mkdtuple2_@0))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@1 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @u1)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@1))
  :named projection_inverse_Prims.Mkdtuple2_@1))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@_1 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x4)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@_1))
  :named projection_inverse_Prims.Mkdtuple2_@_1))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@_2 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x5)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@_2))
  :named projection_inverse_Prims.Mkdtuple2_@_2))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@a (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x2)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@a))
  :named projection_inverse_Prims.Mkdtuple2_@a))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@b (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x3)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@b))
  :named projection_inverse_Prims.Mkdtuple2_@b))
; Projection inverse
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(41,4-41,7); use=PulseCore.Heap.fsti(41,4-41,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (PulseCore.Heap.Ref_@0 (PulseCore.Heap.Ref @u0 @x1 @x2 @x3)) @u0)
    :pattern ((PulseCore.Heap.Ref @u0 @x1 @x2 @x3))
    :qid projection_inverse_PulseCore.Heap.Ref_@0))
  :named projection_inverse_PulseCore.Heap.Ref_@0))
; Projection inverse
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(41,4-41,7); use=PulseCore.Heap.fsti(41,4-41,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (PulseCore.Heap.Ref_@a (PulseCore.Heap.Ref @u0 @x1 @x2 @x3)) @x1)
    :pattern ((PulseCore.Heap.Ref @u0 @x1 @x2 @x3))
    :qid projection_inverse_PulseCore.Heap.Ref_@a))
  :named projection_inverse_PulseCore.Heap.Ref_@a))
; Projection inverse
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(41,4-41,7); use=PulseCore.Heap.fsti(41,4-41,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (PulseCore.Heap.Ref_@p (PulseCore.Heap.Ref @u0 @x1 @x2 @x3)) @x2)
    :pattern ((PulseCore.Heap.Ref @u0 @x1 @x2 @x3))
    :qid projection_inverse_PulseCore.Heap.Ref_@p))
  :named projection_inverse_PulseCore.Heap.Ref_@p))
; Projection inverse
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(41,4-41,7); use=PulseCore.Heap.fsti(41,4-41,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (PulseCore.Heap.Ref_@v (PulseCore.Heap.Ref @u0 @x1 @x2 @x3)) @x3)
    :pattern ((PulseCore.Heap.Ref @u0 @x1 @x2 @x3))
    :qid projection_inverse_PulseCore.Heap.Ref_@v))
  :named projection_inverse_PulseCore.Heap.Ref_@v))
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
;;; Fact-ids: Name PulseCore.Heap.full_hheap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(387,20-387,51); use=PulseCore.Heap.fsti(387,20-387,51)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1879502cd153d2bb8838cf8e6baccd33 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap.hheap @u2 @x3))
      ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fsti(387,33-387,49)
      (Valid
       ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fsti(387,33-387,49)
       (PulseCore.Heap.full_heap_pred @u2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1879502cd153d2bb8838cf8e6baccd33 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_1879502cd153d2bb8838cf8e6baccd33))
  :named refinement_interpretation_Tm_refine_1879502cd153d2bb8838cf8e6baccd33))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap.hprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(185,11-185,34); use=PulseCore.Heap.fsti(185,11-185,34)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1b732c4beb09d56c1bc21f3669392fe2 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap.heap @u2))
      ;; def=PulseCore.Heap.fsti(185,20-185,32); use=PulseCore.Heap.fsti(185,20-185,32)
      (Valid
       ;; def=PulseCore.Heap.fsti(185,20-185,32); use=PulseCore.Heap.fsti(185,20-185,32)
       (PulseCore.Heap.interp @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1b732c4beb09d56c1bc21f3669392fe2 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_1b732c4beb09d56c1bc21f3669392fe2))
  :named refinement_interpretation_Tm_refine_1b732c4beb09d56c1bc21f3669392fe2))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap.full_heap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(385,16-385,43); use=PulseCore.Heap.fsti(385,16-385,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_269edae4cc25f2bd50f7b4f690174694 @u2))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap.heap @u2))
      ;; def=PulseCore.Heap.fsti(385,25-385,41); use=PulseCore.Heap.fsti(385,25-385,41)
      (Valid
       ;; def=PulseCore.Heap.fsti(385,25-385,41); use=PulseCore.Heap.fsti(385,25-385,41)
       (PulseCore.Heap.full_heap_pred @u2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_269edae4cc25f2bd50f7b4f690174694 @u2)))
    :qid refinement_interpretation_Tm_refine_269edae4cc25f2bd50f7b4f690174694))
  :named refinement_interpretation_Tm_refine_269edae4cc25f2bd50f7b4f690174694))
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
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap.select_addr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(52,25-52,52); use=PulseCore.Heap.fst(52,25-52,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4cd10bd9030a21782d7ce798a4b9456e @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.Heap.addr)
      ;; def=PulseCore.Heap.fst(52,33-52,50); use=PulseCore.Heap.fst(52,33-52,50)
      (BoxBool_proj_0 (PulseCore.Heap.contains_addr @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4cd10bd9030a21782d7ce798a4b9456e @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_4cd10bd9030a21782d7ce798a4b9456e))
  :named refinement_interpretation_Tm_refine_4cd10bd9030a21782d7ce798a4b9456e))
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
;;; Fact-ids: Name PulseCore.Heap.action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(436,2-436,54); use=PulseCore.Heap.fsti(436,2-436,54)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5560cafeb842afd361005bcb9ebdfb63 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap.pre_action @u2 @u3 @x5 @x4 @x6))
      ;; def=PulseCore.Heap.fsti(436,25-436,52); use=PulseCore.Heap.fsti(436,25-436,52)
      (Valid
       ;; def=PulseCore.Heap.fsti(436,25-436,52); use=PulseCore.Heap.fsti(436,25-436,52)
       (PulseCore.Heap.is_frame_preserving @u3 @u2 @x4 @x5 @x6 @x7 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_5560cafeb842afd361005bcb9ebdfb63 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_5560cafeb842afd361005bcb9ebdfb63))
  :named refinement_interpretation_Tm_refine_5560cafeb842afd361005bcb9ebdfb63))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap.join; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(99,23-99,52); use=PulseCore.Heap.fst(139,4-139,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8e674d733943b7a0a4e1fd1da53454ca @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap.heap @u2))
      ;; def=PulseCore.Heap.fsti(99,36-99,50); use=PulseCore.Heap.fst(139,4-139,8)
      (Valid
       ;; def=PulseCore.Heap.fsti(99,36-99,50); use=PulseCore.Heap.fst(139,4-139,8)
       (PulseCore.Heap.disjoint @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8e674d733943b7a0a4e1fd1da53454ca @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_8e674d733943b7a0a4e1fd1da53454ca))
  :named refinement_interpretation_Tm_refine_8e674d733943b7a0a4e1fd1da53454ca))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap.slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(306,13-306,56); use=PulseCore.Heap.fst(306,13-306,56)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_98377f503f1cdeb250279da090599530 @u2))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.FunctionalExtensionality.restricted_t
        (U_succ @u2)
        U_zero
        (PulseCore.Heap.heap @u2)
        (Tm_abs_6a96268ccffe37b01d2a0ef727c30b51 @u2)))
      ;; def=PulseCore.Heap.fst(306,33-306,54); use=PulseCore.Heap.fst(306,33-306,54)
      (Valid
       ;; def=PulseCore.Heap.fst(306,33-306,54); use=PulseCore.Heap.fst(306,33-306,54)
       (PulseCore.Heap.heap_prop_is_affine @u2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_98377f503f1cdeb250279da090599530 @u2)))
    :qid refinement_interpretation_Tm_refine_98377f503f1cdeb250279da090599530))
  :named refinement_interpretation_Tm_refine_98377f503f1cdeb250279da090599530))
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
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,46-102,78); use=FStar.FunctionalExtensionality.fsti(102,46-102,78)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u2 @u3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x4 @x5 @u2 @u3))
      ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.FunctionalExtensionality.fsti(102,60-102,77)
      (Valid
       ;; def=FStar.FunctionalExtensionality.fsti(102,60-102,77); use=FStar.FunctionalExtensionality.fsti(102,60-102,77)
       (FStar.FunctionalExtensionality.is_restricted @u2 @u3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u2 @u3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a94de11175d00fdbbdf07b37c09f231c))
  :named refinement_interpretation_Tm_refine_a94de11175d00fdbbdf07b37c09f231c))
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
;;; Fact-ids: Name PulseCore.Heap.join_cells; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(133,29-133,64); use=PulseCore.Heap.fst(133,29-133,64)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d19534a0bb80160c41d95f9649f0003f @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap.cell @u2))
      ;; def=PulseCore.Heap.fst(133,42-133,62); use=PulseCore.Heap.fst(133,42-133,62)
      (Valid
       ;; def=PulseCore.Heap.fst(133,42-133,62); use=PulseCore.Heap.fst(133,42-133,62)
       (PulseCore.Heap.disjoint_cells @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d19534a0bb80160c41d95f9649f0003f @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_d19534a0bb80160c41d95f9649f0003f))
  :named refinement_interpretation_Tm_refine_d19534a0bb80160c41d95f9649f0003f))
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
;;; Fact-ids: Name PulseCore.Heap.a_heap_prop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(153,18-153,60); use=PulseCore.Heap.fsti(153,18-153,60)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f12c85a454095668d79ddceb173771c5 @u2))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u2))
      ;; def=PulseCore.Heap.fsti(153,37-153,58); use=PulseCore.Heap.fsti(153,37-153,58)
      (Valid
       ;; def=PulseCore.Heap.fsti(153,37-153,58); use=PulseCore.Heap.fsti(153,37-153,58)
       (PulseCore.Heap.heap_prop_is_affine @u2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f12c85a454095668d79ddceb173771c5 @u2)))
    :qid refinement_interpretation_Tm_refine_f12c85a454095668d79ddceb173771c5))
  :named refinement_interpretation_Tm_refine_f12c85a454095668d79ddceb173771c5))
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
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap.as_slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(172,32-172,70); use=PulseCore.Heap.fst(314,4-314,13)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fc306130bd395973e91f08919f8e5503 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Heap.slprop @u2))
      ;; def=PulseCore.Heap.fsti(172,41-172,69); use=PulseCore.Heap.fst(314,4-314,13)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.Heap.heap @u2))
         ;; def=PulseCore.Heap.fsti(172,50-172,69); use=PulseCore.Heap.fst(314,4-314,13)
         (iff
          ;; def=PulseCore.Heap.fsti(172,50-172,60); use=PulseCore.Heap.fst(314,4-314,13)
          (Valid
           ;; def=PulseCore.Heap.fsti(172,50-172,60); use=PulseCore.Heap.fst(314,4-314,13)
           (PulseCore.Heap.interp @u2 @x1 @x4))
          ;; def=PulseCore.Heap.fsti(172,66-172,69); use=PulseCore.Heap.fst(314,4-314,13)
          (Valid
           ;; def=PulseCore.Heap.fsti(172,66-172,69); use=PulseCore.Heap.fst(314,4-314,13)
           (ApplyTT @x3 @x4))))
        :qid refinement_interpretation_Tm_refine_fc306130bd395973e91f08919f8e5503.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fc306130bd395973e91f08919f8e5503 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_fc306130bd395973e91f08919f8e5503))
  :named refinement_interpretation_Tm_refine_fc306130bd395973e91f08919f8e5503))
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
;;; Fact-ids: Name PulseCore.Heap.full_hheap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(387,20-387,51); use=PulseCore.Heap.fsti(387,20-387,51)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_1879502cd153d2bb8838cf8e6baccd33 @u0 @x1) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_refine_1879502cd153d2bb8838cf8e6baccd33 @u0 @x1) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_1879502cd153d2bb8838cf8e6baccd33))
  :named refinement_kinding_Tm_refine_1879502cd153d2bb8838cf8e6baccd33))
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
  :named refinement_kinding_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
; refinement kinding
;;; Fact-ids: Name PulseCore.Heap.select_addr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(52,25-52,52); use=PulseCore.Heap.fst(52,25-52,52)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_4cd10bd9030a21782d7ce798a4b9456e @u0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4cd10bd9030a21782d7ce798a4b9456e @u0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4cd10bd9030a21782d7ce798a4b9456e))
  :named refinement_kinding_Tm_refine_4cd10bd9030a21782d7ce798a4b9456e))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name PulseCore.Heap.action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(436,2-436,54); use=PulseCore.Heap.fsti(436,2-436,54)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_refine_5560cafeb842afd361005bcb9ebdfb63 @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_succ @u0) @u1)))
    :pattern
     ((HasType
       (Tm_refine_5560cafeb842afd361005bcb9ebdfb63 @u0 @u1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_succ @u0) @u1))))
    :qid refinement_kinding_Tm_refine_5560cafeb842afd361005bcb9ebdfb63))
  :named refinement_kinding_Tm_refine_5560cafeb842afd361005bcb9ebdfb63))
; refinement kinding
;;; Fact-ids: Name PulseCore.Heap.slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(306,13-306,56); use=PulseCore.Heap.fst(306,13-306,56)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_refine_98377f503f1cdeb250279da090599530 @u0)
     (Tm_type (U_max (U_succ @u0) U_zero)))
    :pattern
     ((HasType
       (Tm_refine_98377f503f1cdeb250279da090599530 @u0)
       (Tm_type (U_max (U_succ @u0) U_zero))))
    :qid refinement_kinding_Tm_refine_98377f503f1cdeb250279da090599530))
  :named refinement_kinding_Tm_refine_98377f503f1cdeb250279da090599530))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,46-102,78); use=FStar.FunctionalExtensionality.fsti(102,46-102,78)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3)
     (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType
       (Tm_refine_a94de11175d00fdbbdf07b37c09f231c @u0 @u1 @x2 @x3)
       (Tm_type (U_max @u1 @u0))))
    :qid refinement_kinding_Tm_refine_a94de11175d00fdbbdf07b37c09f231c))
  :named refinement_kinding_Tm_refine_a94de11175d00fdbbdf07b37c09f231c))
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
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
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
;;; Fact-ids: Name PulseCore.Heap.a_heap_prop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(153,18-153,60); use=PulseCore.Heap.fsti(153,18-153,60)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_f12c85a454095668d79ddceb173771c5 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_refine_f12c85a454095668d79ddceb173771c5 @u0) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_f12c85a454095668d79ddceb173771c5))
  :named refinement_kinding_Tm_refine_f12c85a454095668d79ddceb173771c5))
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
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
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
      (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (Prims.dtuple2 @u1 @u2 @x7 @x8))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (Prims.dtuple2 @u1 @u2 @x7 @x8)))
    :qid subterm_ordering_Prims.Mkdtuple2))
  :named subterm_ordering_Prims.Mkdtuple2))
; subterm ordering
;;; Fact-ids: Name PulseCore.Heap.cell; Namespace PulseCore.Heap; Name PulseCore.Heap.Ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(41,4-41,7); use=PulseCore.Heap.fsti(41,4-41,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (PulseCore.Heap.Ref @u1 @x2 @x3 @x4) (PulseCore.Heap.cell @u1))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (PulseCore.Heap.Ref @u1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (PulseCore.Heap.Ref @u1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (PulseCore.Heap.Ref @u1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (PulseCore.Heap.Ref @u1 @x2 @x3 @x4) (PulseCore.Heap.cell @u1)))
    :qid subterm_ordering_PulseCore.Heap.Ref))
  :named subterm_ordering_PulseCore.Heap.Ref))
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
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= (ApplyTT (ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2) @x3) (Prims.dtuple2 @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2) @x3))
    :pattern ((Prims.dtuple2 @u0 @u1 @x2 @x3))
    :qid token_correspondence_Prims.dtuple2@tok))
  :named token_correspondence_Prims.dtuple2@tok))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,4-48,7); use=FStar.FunctionalExtensionality.fsti(48,4-48,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1))
      (HasType @x5 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     (HasType (FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((FStar.FunctionalExtensionality.feq @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.FunctionalExtensionality.feq))
  :named typing_FStar.FunctionalExtensionality.feq))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.is_restricted; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(94,4-94,17); use=FStar.FunctionalExtensionality.fsti(94,4-94,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     (HasType (FStar.FunctionalExtensionality.is_restricted @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.FunctionalExtensionality.is_restricted @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.FunctionalExtensionality.is_restricted))
  :named typing_FStar.FunctionalExtensionality.is_restricted))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.on_domain; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(74,4-74,13); use=FStar.FunctionalExtensionality.fsti(74,4-74,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
     (HasType
      (FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4)
      (Tm_arrow_505f8adb466dc430d209c7de298af914 @x2 @x3 @u0 @u1)))
    :pattern ((FStar.FunctionalExtensionality.on_domain @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.FunctionalExtensionality.on_domain))
  :named typing_FStar.FunctionalExtensionality.on_domain))
; free var typing
;;; Fact-ids: Name FStar.FunctionalExtensionality.restricted_t; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(102,4-102,16); use=FStar.FunctionalExtensionality.fsti(102,4-102,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0)))
     (HasType
      (FStar.FunctionalExtensionality.restricted_t @u0 @u1 @x2 @x3)
      (Tm_type (U_max @u1 @u0))))
    :pattern ((FStar.FunctionalExtensionality.restricted_t @u0 @u1 @x2 @x3))
    :qid typing_FStar.FunctionalExtensionality.restricted_t))
  :named typing_FStar.FunctionalExtensionality.restricted_t))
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
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,4-24,10); use=FStar.PCM.fst(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.symrel @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.PCM.symrel @u0 @x1))
    :qid typing_FStar.PCM.symrel))
  :named typing_FStar.PCM.symrel))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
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
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! ;; def=Prims.fst(190,4-190,9); use=Prims.fst(190,4-190,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.prop) (HasType @x1 Prims.prop))
     (HasType (Prims.l_iff @x0 @x1) Prims.prop))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid typing_Prims.l_iff))
  :named typing_Prims.l_iff))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.a_heap_prop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(153,4-153,15); use=PulseCore.Heap.fsti(153,4-153,15)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.a_heap_prop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.a_heap_prop @u0))
    :qid typing_PulseCore.Heap.a_heap_prop))
  :named typing_PulseCore.Heap.a_heap_prop))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(434,4-434,10); use=PulseCore.Heap.fsti(434,4-434,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 Prims.bool)
      (HasType @x3 (PulseCore.Heap.slprop @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_arrow_ada200d99071a6efc8d933c91b58b623 @x4 @u0 @u1)))
     (HasType (PulseCore.Heap.action @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type (U_max @u1 (U_succ @u0)))))
    :pattern ((PulseCore.Heap.action @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_PulseCore.Heap.action))
  :named typing_PulseCore.Heap.action))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.addr; Namespace PulseCore.Heap
(assert
 (! (HasType PulseCore.Heap.addr (Tm_type U_zero)) :named typing_PulseCore.Heap.addr))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.as_slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(314,4-314,13); use=PulseCore.Heap.fst(314,4-314,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap.a_heap_prop @u0))
     (HasType
      (PulseCore.Heap.as_slprop @u0 @x1)
      (Tm_refine_fc306130bd395973e91f08919f8e5503 @u0 @x1)))
    :pattern ((PulseCore.Heap.as_slprop @u0 @x1))
    :qid typing_PulseCore.Heap.as_slprop))
  :named typing_PulseCore.Heap.as_slprop))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.contains_addr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(43,4-43,17); use=PulseCore.Heap.fst(43,4-43,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap.heap @u0)) (HasType @x2 PulseCore.Heap.addr))
     (HasType (PulseCore.Heap.contains_addr @u0 @x1 @x2) Prims.bool))
    :pattern ((PulseCore.Heap.contains_addr @u0 @x1 @x2))
    :qid typing_PulseCore.Heap.contains_addr))
  :named typing_PulseCore.Heap.contains_addr))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.ctr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(28,4-28,7); use=PulseCore.Heap.fst(28,4-28,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap.heap @u0))
     (HasType (PulseCore.Heap.ctr @u0 @x1) Prims.nat))
    :pattern ((PulseCore.Heap.ctr @u0 @x1))
    :qid typing_PulseCore.Heap.ctr))
  :named typing_PulseCore.Heap.ctr))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.disjoint; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(116,4-116,12); use=PulseCore.Heap.fst(116,4-116,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap.heap @u0)) (HasType @x2 (PulseCore.Heap.heap @u0)))
     (HasType (PulseCore.Heap.disjoint @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.Heap.disjoint @u0 @x1 @x2))
    :qid typing_PulseCore.Heap.disjoint))
  :named typing_PulseCore.Heap.disjoint))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.disjoint_addr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(85,4-85,17); use=PulseCore.Heap.fst(85,4-85,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.Heap.heap @u0))
      (HasType @x2 (PulseCore.Heap.heap @u0))
      (HasType @x3 PulseCore.Heap.addr))
     (HasType (PulseCore.Heap.disjoint_addr @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((PulseCore.Heap.disjoint_addr @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.Heap.disjoint_addr))
  :named typing_PulseCore.Heap.disjoint_addr))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.disjoint_cells; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(70,4-70,18); use=PulseCore.Heap.fst(70,4-70,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap.cell @u0)) (HasType @x2 (PulseCore.Heap.cell @u0)))
     (HasType (PulseCore.Heap.disjoint_cells @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.Heap.disjoint_cells @u0 @x1 @x2))
    :qid typing_PulseCore.Heap.disjoint_cells))
  :named typing_PulseCore.Heap.disjoint_cells))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.equiv; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(196,4-196,9); use=PulseCore.Heap.fsti(196,4-196,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap.slprop @u0)) (HasType @x2 (PulseCore.Heap.slprop @u0)))
     (HasType (PulseCore.Heap.equiv @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.Heap.equiv @u0 @x1 @x2))
    :qid typing_PulseCore.Heap.equiv))
  :named typing_PulseCore.Heap.equiv))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.frame_related_heaps; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(442,4-442,23); use=PulseCore.Heap.fsti(442,4-442,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.Heap.full_heap @u0))
      (HasType @x2 (PulseCore.Heap.full_heap @u0))
      (HasType @x3 (PulseCore.Heap.slprop @u0))
      (HasType @x4 (PulseCore.Heap.slprop @u0))
      (HasType @x5 (PulseCore.Heap.slprop @u0))
      (HasType @x6 Prims.bool))
     (HasType (PulseCore.Heap.frame_related_heaps @u0 @x1 @x2 @x3 @x4 @x5 @x6) Prims.prop))
    :pattern ((PulseCore.Heap.frame_related_heaps @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_PulseCore.Heap.frame_related_heaps))
  :named typing_PulseCore.Heap.frame_related_heaps))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.full_cell; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(715,4-715,13); use=PulseCore.Heap.fst(715,4-715,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap.cell @u0))
     (HasType (PulseCore.Heap.full_cell @u0 @x1) Prims.prop))
    :pattern ((PulseCore.Heap.full_cell @u0 @x1))
    :qid typing_PulseCore.Heap.full_cell))
  :named typing_PulseCore.Heap.full_cell))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.full_heap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(385,4-385,13); use=PulseCore.Heap.fsti(385,4-385,13)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.full_heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.full_heap @u0))
    :qid typing_PulseCore.Heap.full_heap))
  :named typing_PulseCore.Heap.full_heap))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.full_heap_pred; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(719,4-719,18); use=PulseCore.Heap.fst(719,4-719,18)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap.heap @u0))
     (HasType (PulseCore.Heap.full_heap_pred @u0 @x1) Prims.prop))
    :pattern ((PulseCore.Heap.full_heap_pred @u0 @x1))
    :qid typing_PulseCore.Heap.full_heap_pred))
  :named typing_PulseCore.Heap.full_heap_pred))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.full_hheap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(387,4-387,14); use=PulseCore.Heap.fsti(387,4-387,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap.slprop @u0))
     (HasType (PulseCore.Heap.full_hheap @u0 @x1) (Tm_type (U_succ @u0))))
    :pattern ((PulseCore.Heap.full_hheap @u0 @x1))
    :qid typing_PulseCore.Heap.full_hheap))
  :named typing_PulseCore.Heap.full_hheap))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.heap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(25,5-25,9); use=PulseCore.Heap.fst(25,5-25,9)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.heap @u0))
    :qid typing_PulseCore.Heap.heap))
  :named typing_PulseCore.Heap.heap))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.heap_prop_is_affine; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(147,4-147,23); use=PulseCore.Heap.fsti(147,4-147,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u0))
     (HasType (PulseCore.Heap.heap_prop_is_affine @u0 @x1) Prims.prop))
    :pattern ((PulseCore.Heap.heap_prop_is_affine @u0 @x1))
    :qid typing_PulseCore.Heap.heap_prop_is_affine))
  :named typing_PulseCore.Heap.heap_prop_is_affine))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.hheap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(190,4-190,9); use=PulseCore.Heap.fsti(190,4-190,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (PulseCore.Heap.slprop @u0))
     (HasType (PulseCore.Heap.hheap @u0 @x1) (Tm_type (U_succ @u0))))
    :pattern ((PulseCore.Heap.hheap @u0 @x1))
    :qid typing_PulseCore.Heap.hheap))
  :named typing_PulseCore.Heap.hheap))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.interp; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(310,4-310,10); use=PulseCore.Heap.fst(310,4-310,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap.slprop @u0)) (HasType @x2 (PulseCore.Heap.heap @u0)))
     (HasType (PulseCore.Heap.interp @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.Heap.interp @u0 @x1 @x2))
    :qid typing_PulseCore.Heap.interp))
  :named typing_PulseCore.Heap.interp))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.is_frame_preserving; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(420,4-420,23); use=PulseCore.Heap.fsti(420,4-420,23)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (PulseCore.Heap.slprop @u1))
      (HasType @x4 (Tm_arrow_ada200d99071a6efc8d933c91b58b623 @x2 @u1 @u0))
      (HasType @x5 Prims.bool)
      (HasType @x6 (PulseCore.Heap.pre_action @u1 @u0 @x3 @x2 @x4)))
     (HasType (PulseCore.Heap.is_frame_preserving @u0 @u1 @x2 @x3 @x4 @x5 @x6) Prims.prop))
    :pattern ((PulseCore.Heap.is_frame_preserving @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_PulseCore.Heap.is_frame_preserving))
  :named typing_PulseCore.Heap.is_frame_preserving))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.join; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(139,4-139,8); use=PulseCore.Heap.fst(139,4-139,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.Heap.heap @u0))
      (HasType @x2 (Tm_refine_8e674d733943b7a0a4e1fd1da53454ca @u0 @x1)))
     (HasType (PulseCore.Heap.join @u0 @x1 @x2) (PulseCore.Heap.heap @u0)))
    :pattern ((PulseCore.Heap.join @u0 @x1 @x2))
    :qid typing_PulseCore.Heap.join))
  :named typing_PulseCore.Heap.join))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.join_cells; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(133,4-133,14); use=PulseCore.Heap.fst(133,4-133,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.Heap.cell @u0))
      (HasType @x2 (Tm_refine_d19534a0bb80160c41d95f9649f0003f @u0 @x1)))
     (HasType (PulseCore.Heap.join_cells @u0 @x1 @x2) (PulseCore.Heap.cell @u0)))
    :pattern ((PulseCore.Heap.join_cells @u0 @x1 @x2))
    :qid typing_PulseCore.Heap.join_cells))
  :named typing_PulseCore.Heap.join_cells))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.max; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(34,4-34,7); use=PulseCore.Heap.fsti(34,4-34,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat))
     (HasType (PulseCore.Heap.max @x0 @x1) Prims.nat))
    :pattern ((PulseCore.Heap.max @x0 @x1))
    :qid typing_PulseCore.Heap.max))
  :named typing_PulseCore.Heap.max))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.mem_equiv; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(200,4-200,13); use=PulseCore.Heap.fst(200,4-200,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap.heap @u0)) (HasType @x2 (PulseCore.Heap.heap @u0)))
     (HasType (PulseCore.Heap.mem_equiv @u0 @x1 @x2) Prims.prop))
    :pattern ((PulseCore.Heap.mem_equiv @u0 @x1 @x2))
    :qid typing_PulseCore.Heap.mem_equiv))
  :named typing_PulseCore.Heap.mem_equiv))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.pre_action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(394,4-394,14); use=PulseCore.Heap.fsti(394,4-394,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (PulseCore.Heap.slprop @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_ada200d99071a6efc8d933c91b58b623 @x3 @u0 @u1)))
     (HasType (PulseCore.Heap.pre_action @u0 @u1 @x2 @x3 @x4) (Tm_type (U_max @u1 (U_succ @u0)))))
    :pattern ((PulseCore.Heap.pre_action @u0 @u1 @x2 @x3 @x4))
    :qid typing_PulseCore.Heap.pre_action))
  :named typing_PulseCore.Heap.pre_action))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.select; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(31,4-31,10); use=PulseCore.Heap.fst(31,4-31,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.nat) (HasType @x2 (PulseCore.Heap.heap @u0)))
     (HasType
      (PulseCore.Heap.select @u0 @x1 @x2)
      (FStar.Pervasives.Native.option (U_succ @u0) (PulseCore.Heap.cell @u0))))
    :pattern ((PulseCore.Heap.select @u0 @x1 @x2))
    :qid typing_PulseCore.Heap.select))
  :named typing_PulseCore.Heap.select))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.select_addr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(52,4-52,15); use=PulseCore.Heap.fst(52,4-52,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (PulseCore.Heap.heap @u0))
      (HasType @x2 (Tm_refine_4cd10bd9030a21782d7ce798a4b9456e @u0 @x1)))
     (HasType (PulseCore.Heap.select_addr @u0 @x1 @x2) (PulseCore.Heap.cell @u0)))
    :pattern ((PulseCore.Heap.select_addr @u0 @x1 @x2))
    :qid typing_PulseCore.Heap.select_addr))
  :named typing_PulseCore.Heap.select_addr))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(306,4-306,10); use=PulseCore.Heap.fst(306,4-306,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.slprop @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap.slprop @u0))
    :qid typing_PulseCore.Heap.slprop))
  :named typing_PulseCore.Heap.slprop))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.star; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(385,4-385,8); use=PulseCore.Heap.fst(385,4-385,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (PulseCore.Heap.slprop @u0)) (HasType @x2 (PulseCore.Heap.slprop @u0)))
     (HasType (PulseCore.Heap.star @u0 @x1 @x2) (PulseCore.Heap.slprop @u0)))
    :pattern ((PulseCore.Heap.star @u0 @x1 @x2))
    :qid typing_PulseCore.Heap.star))
  :named typing_PulseCore.Heap.star))
; typing_Tm_abs_0403302e7773b69e99d2d6ab98534dee
;;; Fact-ids: Name PulseCore.Heap.is_frame_preserving; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(427,29-431,40); use=PulseCore.Heap.fsti(427,29-431,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_0403302e7773b69e99d2d6ab98534dee @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_arrow_3a7e6f6db8399252bf2b918b64d38832 @u0 @x1 @x2))
    :pattern ((Tm_abs_0403302e7773b69e99d2d6ab98534dee @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_0403302e7773b69e99d2d6ab98534dee))
  :named typing_Tm_abs_0403302e7773b69e99d2d6ab98534dee))
; typing_Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae
;;; Fact-ids: Name PulseCore.Heap.heap_prop_is_affine; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(148,9-148,69); use=PulseCore.Heap.fsti(148,9-148,69)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae @u0 @x1)
     (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u0))
    :pattern ((Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae @u0 @x1))
    :qid typing_Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae))
  :named typing_Tm_abs_2f87d8cc4eba697dacb97f7550bd08ae))
; typing_Tm_abs_39d1a0b31ce58bc393c82ba27178c396
;;; Fact-ids: Name PulseCore.Heap.full_heap_pred; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(720,2-720,61); use=PulseCore.Heap.fst(720,2-720,61)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_39d1a0b31ce58bc393c82ba27178c396 @u0 @x1)
     (Tm_arrow_a5cbe5181bb8f515567703c925741af6 @u0 @x1))
    :pattern ((Tm_abs_39d1a0b31ce58bc393c82ba27178c396 @u0 @x1))
    :qid typing_Tm_abs_39d1a0b31ce58bc393c82ba27178c396))
  :named typing_Tm_abs_39d1a0b31ce58bc393c82ba27178c396))
; typing_Tm_abs_520c1999e88cc0354a39b631f422ea87
;;; Fact-ids: Name PulseCore.Heap.disjoint; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(118,4-118,35); use=PulseCore.Heap.fst(118,4-118,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_520c1999e88cc0354a39b631f422ea87 @u0 @x1 @x2)
     Tm_arrow_6e9d76b9dcc3aa97cdda046b1588303d)
    :pattern ((Tm_abs_520c1999e88cc0354a39b631f422ea87 @u0 @x1 @x2))
    :qid typing_Tm_abs_520c1999e88cc0354a39b631f422ea87))
  :named typing_Tm_abs_520c1999e88cc0354a39b631f422ea87))
; typing_Tm_abs_57011c67b0df6a4b0efffe9cc92c079a
;;; Fact-ids: Name PulseCore.Heap.star; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(386,37-390,20); use=PulseCore.Heap.fst(386,37-390,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_57011c67b0df6a4b0efffe9cc92c079a @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u0))
    :pattern ((Tm_abs_57011c67b0df6a4b0efffe9cc92c079a @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_57011c67b0df6a4b0efffe9cc92c079a))
  :named typing_Tm_abs_57011c67b0df6a4b0efffe9cc92c079a))
; typing_Tm_abs_6a96268ccffe37b01d2a0ef727c30b51
;;; Fact-ids: Name PulseCore.Heap.slprop; Namespace PulseCore.Heap
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.Heap.fst(306,21-306,24)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_6a96268ccffe37b01d2a0ef727c30b51 @u0)
     (Tm_arrow_73d5d5d80a01c15d2b4305fde17fdb59 @u0))
    :pattern ((Tm_abs_6a96268ccffe37b01d2a0ef727c30b51 @u0))
    :qid typing_Tm_abs_6a96268ccffe37b01d2a0ef727c30b51))
  :named typing_Tm_abs_6a96268ccffe37b01d2a0ef727c30b51))
; typing_Tm_abs_7ae4b74ad2694204c5d0733b63d0a941
;;; Fact-ids: Name PulseCore.Heap.mem_equiv; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(201,22-201,58); use=PulseCore.Heap.fst(201,22-201,58)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_7ae4b74ad2694204c5d0733b63d0a941 @u0 @x1 @x2)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_7ae4b74ad2694204c5d0733b63d0a941 @u0 @x1 @x2))
    :qid typing_Tm_abs_7ae4b74ad2694204c5d0733b63d0a941))
  :named typing_Tm_abs_7ae4b74ad2694204c5d0733b63d0a941))
; typing_Tm_abs_9de60329f3d7ead1ddfa855c57c11ade
;;; Fact-ids: Name PulseCore.Heap.star; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(386,37-390,20); use=PulseCore.Heap.fst(386,37-390,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_9de60329f3d7ead1ddfa855c57c11ade @u0 @x1 @x2 @x3)
     (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u0))
    :pattern ((Tm_abs_9de60329f3d7ead1ddfa855c57c11ade @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_9de60329f3d7ead1ddfa855c57c11ade))
  :named typing_Tm_abs_9de60329f3d7ead1ddfa855c57c11ade))
; typing_Tm_abs_a75cec2915107c0935a4203c94bd84c7
;;; Fact-ids: Name FStar.FunctionalExtensionality.feq; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(48,56-48,100); use=FStar.FunctionalExtensionality.fsti(48,56-48,100)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x0 @u1 @u2 @x3 @x4 @x5)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a75cec2915107c0935a4203c94bd84c7 @x0 @u1 @u2 @x3 @x4 @x5))
    :qid typing_Tm_abs_a75cec2915107c0935a4203c94bd84c7))
  :named typing_Tm_abs_a75cec2915107c0935a4203c94bd84c7))
; typing_Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3
;;; Fact-ids: Name PulseCore.Heap.heap_prop_is_affine; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(148,9-148,69); use=PulseCore.Heap.fsti(148,9-148,69)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3 @u0 @x1 @x2)
     (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u0))
    :pattern ((Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3 @u0 @x1 @x2))
    :qid typing_Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3))
  :named typing_Tm_abs_b7bafc6f4b50214eb0a620ccf28038f3))
; typing_Tm_abs_c2fc6a29c3e574c45ed07f751607e4a9
;;; Fact-ids: Name PulseCore.Heap.star; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(386,30-390,20); use=PulseCore.Heap.fst(386,30-390,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_c2fc6a29c3e574c45ed07f751607e4a9 @u0 @x1 @x2)
     (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u0))
    :pattern ((Tm_abs_c2fc6a29c3e574c45ed07f751607e4a9 @u0 @x1 @x2))
    :qid typing_Tm_abs_c2fc6a29c3e574c45ed07f751607e4a9))
  :named typing_Tm_abs_c2fc6a29c3e574c45ed07f751607e4a9))
; typing_Tm_abs_d953a3405f1683da0c7c32990e0291d8
;;; Fact-ids: Name PulseCore.Heap.pre_action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(397,27-397,45); use=PulseCore.Heap.fsti(397,27-397,45)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term))
   (! (HasType
     (Tm_abs_d953a3405f1683da0c7c32990e0291d8 @x0 @u1 @u2 @x3)
     (Tm_arrow_0ef7e23917f1728df7914782b4b55db1 @x0 @u1 @u2))
    :pattern ((Tm_abs_d953a3405f1683da0c7c32990e0291d8 @x0 @u1 @u2 @x3))
    :qid typing_Tm_abs_d953a3405f1683da0c7c32990e0291d8))
  :named typing_Tm_abs_d953a3405f1683da0c7c32990e0291d8))
; typing_Tm_abs_e386b0e01fdb6ca18758017a239533db
;;; Fact-ids: Name PulseCore.Heap.is_frame_preserving; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(427,29-431,40); use=PulseCore.Heap.fsti(427,29-431,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_e386b0e01fdb6ca18758017a239533db @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_d1141e7ff956ae2b992be6a4e23f49b2 @u0))
    :pattern ((Tm_abs_e386b0e01fdb6ca18758017a239533db @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_e386b0e01fdb6ca18758017a239533db))
  :named typing_Tm_abs_e386b0e01fdb6ca18758017a239533db))
; typing_Tm_abs_f1b265c5e7e3ac8d2a222642fc09296f
;;; Fact-ids: Name PulseCore.Heap.equiv; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(197,2-197,40); use=PulseCore.Heap.fsti(197,2-197,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_f1b265c5e7e3ac8d2a222642fc09296f @u0 @x1 @x2)
     (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u0))
    :pattern ((Tm_abs_f1b265c5e7e3ac8d2a222642fc09296f @u0 @x1 @x2))
    :qid typing_Tm_abs_f1b265c5e7e3ac8d2a222642fc09296f))
  :named typing_Tm_abs_f1b265c5e7e3ac8d2a222642fc09296f))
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
; universe local constant
(declare-fun uu___59 () Universe)
; universe local constant
(declare-fun uu___60 () Universe)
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


(declare-fun Tm_abs_cb47d2957fc9f3acf5cfaf007f5acea2 (Term Universe Universe Term Term) Term)
; typing_Tm_abs_cb47d2957fc9f3acf5cfaf007f5acea2
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fst(785,8-785,26); use=PulseCore.Heap.fst(1214,14-1227,25)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_cb47d2957fc9f3acf5cfaf007f5acea2 @x0 @u1 @u2 @x3 @x4)
     (Tm_arrow_0ef7e23917f1728df7914782b4b55db1 @x0 @u1 @u2))
    :pattern ((Tm_abs_cb47d2957fc9f3acf5cfaf007f5acea2 @x0 @u1 @u2 @x3 @x4))
    :qid typing_Tm_abs_cb47d2957fc9f3acf5cfaf007f5acea2))
  :named typing_Tm_abs_cb47d2957fc9f3acf5cfaf007f5acea2))
; interpretation_Tm_abs_cb47d2957fc9f3acf5cfaf007f5acea2
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fst(785,8-785,26); use=PulseCore.Heap.fst(1214,14-1227,25)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_cb47d2957fc9f3acf5cfaf007f5acea2 @x1 @u2 @u3 @x4 @x5) @x0)
     (PulseCore.Heap.full_hheap @u2 (PulseCore.Heap.star @u2 (ApplyTT @x4 @x0) @x5)))
    :pattern ((ApplyTT (Tm_abs_cb47d2957fc9f3acf5cfaf007f5acea2 @x1 @u2 @u3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_cb47d2957fc9f3acf5cfaf007f5acea2))
  :named interpretation_Tm_abs_cb47d2957fc9f3acf5cfaf007f5acea2))



(declare-fun
 Tm_refine_faf5f87a572500c13e4ae2e7b9c7d358
 (Universe Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fst(1221,20-1222,69); use=PulseCore.Heap.fst(1214,14-1227,25)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_refine_faf5f87a572500c13e4ae2e7b9c7d358 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_faf5f87a572500c13e4ae2e7b9c7d358 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_faf5f87a572500c13e4ae2e7b9c7d358))
  :named refinement_kinding_Tm_refine_faf5f87a572500c13e4ae2e7b9c7d358))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fst(1221,20-1222,69); use=PulseCore.Heap.fst(1214,14-1227,25)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_faf5f87a572500c13e4ae2e7b9c7d358 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.Heap.fst(1221,20-1222,69); use=PulseCore.Heap.fst(1214,14-1227,25)
      (implies
       ;; def=PulseCore.Heap.fst(1221,21-1221,65); use=PulseCore.Heap.fst(1214,14-1227,25)
       (Valid
        ;; def=PulseCore.Heap.fst(1221,21-1221,65); use=PulseCore.Heap.fst(1214,14-1227,25)
        (PulseCore.Heap.interp
         @u2
         (PulseCore.Heap.star @u2 (PulseCore.Heap.star @u2 @x3 @x4) @x5)
         @x6))
       ;; def=PulseCore.Heap.fst(1222,21-1222,68); use=PulseCore.Heap.fst(1214,14-1227,25)
       (Valid
        ;; def=PulseCore.Heap.fst(1222,21-1222,68); use=PulseCore.Heap.fst(1214,14-1227,25)
        (PulseCore.Heap.interp
         @u2
         (PulseCore.Heap.star @u2 (PulseCore.Heap.star @u2 (ApplyTT @x7 @x8) @x4) @x5)
         @x9)))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_faf5f87a572500c13e4ae2e7b9c7d358 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_faf5f87a572500c13e4ae2e7b9c7d358))
  :named refinement_interpretation_Tm_refine_faf5f87a572500c13e4ae2e7b9c7d358))
; haseq for Tm_refine_faf5f87a572500c13e4ae2e7b9c7d358
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fst(1221,20-1222,69); use=PulseCore.Heap.fst(1214,14-1227,25)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_faf5f87a572500c13e4ae2e7b9c7d358 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_faf5f87a572500c13e4ae2e7b9c7d358 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_faf5f87a572500c13e4ae2e7b9c7d358))
  :named haseqTm_refine_faf5f87a572500c13e4ae2e7b9c7d358))
; x: slprop   -> squash (interp (star (star pre frame) x) h0 ==> interp (star (star (post b) frame) x) b)
(declare-fun Tm_arrow_614fd6488f5c1be0fb0f1001b6c8bca9 (Universe Term Term Term Term Term Term) Term)
; kinding_Tm_arrow_614fd6488f5c1be0fb0f1001b6c8bca9
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fsti(215,17-215,27); use=PulseCore.Heap.fsti(215,17-215,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_arrow_614fd6488f5c1be0fb0f1001b6c8bca9 @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type (U_succ @u0)))
    :pattern
     ((HasType
       (Tm_arrow_614fd6488f5c1be0fb0f1001b6c8bca9 @u0 @x1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_614fd6488f5c1be0fb0f1001b6c8bca9))
  :named kinding_Tm_arrow_614fd6488f5c1be0fb0f1001b6c8bca9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fsti(215,17-215,27); use=PulseCore.Heap.fsti(215,17-215,27)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_614fd6488f5c1be0fb0f1001b6c8bca9 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_614fd6488f5c1be0fb0f1001b6c8bca9 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid PulseCore.Heap_pre_typing_Tm_arrow_614fd6488f5c1be0fb0f1001b6c8bca9))
  :named PulseCore.Heap_pre_typing_Tm_arrow_614fd6488f5c1be0fb0f1001b6c8bca9))
; interpretation_Tm_arrow_614fd6488f5c1be0fb0f1001b6c8bca9
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fsti(215,17-215,27); use=PulseCore.Heap.fsti(215,17-215,27)
  (forall
    ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_614fd6488f5c1be0fb0f1001b6c8bca9 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      ;; def=PulseCore.Heap.fsti(215,17-215,27); use=PulseCore.Heap.fsti(215,17-215,27)
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 (PulseCore.Heap.slprop @u1))
         (HasType
          (ApplyTT @x0 @x8)
          (Tm_refine_faf5f87a572500c13e4ae2e7b9c7d358 @u1 @x2 @x3 @x8 @x4 @x5 @x6 @x7)))
        :pattern ((ApplyTT @x0 @x8))
        :qid PulseCore.Heap_interpretation_Tm_arrow_614fd6488f5c1be0fb0f1001b6c8bca9.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_614fd6488f5c1be0fb0f1001b6c8bca9 @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_614fd6488f5c1be0fb0f1001b6c8bca9))
  :named PulseCore.Heap_interpretation_Tm_arrow_614fd6488f5c1be0fb0f1001b6c8bca9))
(declare-fun
 Tm_refine_684f3538ac6addb78af4ac93d54e297a
 (Universe Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.Heap.fst(1214,14-1227,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_684f3538ac6addb78af4ac93d54e297a @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_684f3538ac6addb78af4ac93d54e297a @u0 @x1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_684f3538ac6addb78af4ac93d54e297a))
  :named refinement_kinding_Tm_refine_684f3538ac6addb78af4ac93d54e297a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.Heap.fst(1214,14-1227,25)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_684f3538ac6addb78af4ac93d54e297a @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.Heap.fst(1214,14-1227,25)
      (forall ((@x9 Term))
       (! (implies
         (and
          (HasType @x9 (PulseCore.Heap.slprop @u2))
          ;; def=PulseCore.Heap.fst(1221,21-1221,65); use=PulseCore.Heap.fst(1214,14-1227,25)
          (Valid
           ;; def=PulseCore.Heap.fst(1221,21-1221,65); use=PulseCore.Heap.fst(1214,14-1227,25)
           (PulseCore.Heap.interp
            @u2
            (PulseCore.Heap.star @u2 (PulseCore.Heap.star @u2 @x3 @x4) @x9)
            @x5)))
         ;; def=PulseCore.Heap.fst(1222,21-1222,68); use=PulseCore.Heap.fst(1214,14-1227,25)
         (Valid
          ;; def=PulseCore.Heap.fst(1222,21-1222,68); use=PulseCore.Heap.fst(1214,14-1227,25)
          (PulseCore.Heap.interp
           @u2
           (PulseCore.Heap.star @u2 (PulseCore.Heap.star @u2 (ApplyTT @x6 @x7) @x4) @x9)
           @x8)))
        :qid refinement_interpretation_Tm_refine_684f3538ac6addb78af4ac93d54e297a.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_684f3538ac6addb78af4ac93d54e297a @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_684f3538ac6addb78af4ac93d54e297a))
  :named refinement_interpretation_Tm_refine_684f3538ac6addb78af4ac93d54e297a))
; haseq for Tm_refine_684f3538ac6addb78af4ac93d54e297a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=PulseCore.Heap.fst(1214,14-1227,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_684f3538ac6addb78af4ac93d54e297a @u0 @x1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_684f3538ac6addb78af4ac93d54e297a @u0 @x1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_684f3538ac6addb78af4ac93d54e297a))
  :named haseqTm_refine_684f3538ac6addb78af4ac93d54e297a))








(declare-fun Tm_abs_7d67744f85ec1608c2c83cab8c2bf78c (Universe Term Term Term Term Term Term) Term)
; typing_Tm_abs_7d67744f85ec1608c2c83cab8c2bf78c
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fst(1219,21-1219,89); use=PulseCore.Heap.fst(1219,21-1219,89)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_7d67744f85ec1608c2c83cab8c2bf78c @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_arrow_d1141e7ff956ae2b992be6a4e23f49b2 @u0))
    :pattern ((Tm_abs_7d67744f85ec1608c2c83cab8c2bf78c @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_Tm_abs_7d67744f85ec1608c2c83cab8c2bf78c))
  :named typing_Tm_abs_7d67744f85ec1608c2c83cab8c2bf78c))
; interpretation_Tm_abs_7d67744f85ec1608c2c83cab8c2bf78c
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fst(1219,21-1219,89); use=PulseCore.Heap.fst(1219,21-1219,89)
  (forall
    ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_7d67744f85ec1608c2c83cab8c2bf78c @u1 @x2 @x3 @x4 @x5 @x6 @x7) @x0)
     (PulseCore.Heap.frame_related_heaps @u1 @x2 @x3 @x4 (ApplyTT @x5 @x6) @x0 @x7))
    :pattern ((ApplyTT (Tm_abs_7d67744f85ec1608c2c83cab8c2bf78c @u1 @x2 @x3 @x4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_7d67744f85ec1608c2c83cab8c2bf78c))
  :named interpretation_Tm_abs_7d67744f85ec1608c2c83cab8c2bf78c))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fst(1219,21-1219,89); use=PulseCore.Heap.fst(1219,21-1219,89)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       (U_succ @u0)
       (PulseCore.Heap.slprop @u0)
       (Tm_abs_7d67744f85ec1608c2c83cab8c2bf78c @u0 @x1 @x2 @x3 @x4 @x5 @x6)))
     ;; def=PulseCore.Heap.fst(1219,21-1219,89); use=PulseCore.Heap.fst(1219,21-1219,89)
     (forall ((@x7 Term))
      (! (implies
        (HasType @x7 (PulseCore.Heap.slprop @u0))
        ;; def=PulseCore.Heap.fst(1219,37-1219,88); use=PulseCore.Heap.fst(1219,37-1219,88)
        (Valid
         ;; def=PulseCore.Heap.fst(1219,37-1219,88); use=PulseCore.Heap.fst(1219,37-1219,88)
         (PulseCore.Heap.frame_related_heaps @u0 @x1 @x2 @x3 (ApplyTT @x4 @x5) @x7 @x6)))
       :qid l_quant_interp_2e21a6f40522e746d1887f136339670f.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        (U_succ @u0)
        (PulseCore.Heap.slprop @u0)
        (Tm_abs_7d67744f85ec1608c2c83cab8c2bf78c @u0 @x1 @x2 @x3 @x4 @x5 @x6))))
    :qid l_quant_interp_2e21a6f40522e746d1887f136339670f))
  :named l_quant_interp_2e21a6f40522e746d1887f136339670f))






; Encoding query formula : forall (a: Type)
;   (immut: Prims.bool)
;   (pre: PulseCore.Heap.slprop)
;   (post: (_: a -> PulseCore.Heap.slprop))
;   (frame: PulseCore.Heap.slprop)
;   (f: PulseCore.Heap.action pre a post).
;   (* - Could not prove post-condition *)
;   forall (h0: PulseCore.Heap.full_hheap (PulseCore.Heap.star pre frame)).
;     (* - Could not prove post-condition *)
;     forall (p:
;       Prims.pure_post (x: a & PulseCore.Heap.full_hheap (PulseCore.Heap.star (post x) frame))).
;       (forall (pure_result: x: a & PulseCore.Heap.full_hheap (PulseCore.Heap.star (post x) frame)).
;           (let (| x , m1 |) = pure_result in
;             forall (frame: PulseCore.Heap.slprop).
;               PulseCore.Heap.frame_related_heaps h0
;                 m1
;                 (PulseCore.Heap.star pre frame)
;                 (PulseCore.Heap.star (post x) frame)
;                 frame
;                 immut) ==>
;           p pure_result) ==>
;       PulseCore.Heap.interp (PulseCore.Heap.star pre frame) h0 /\
;       (forall (pure_result: Prims.unit).
;           PulseCore.Heap.interp (PulseCore.Heap.star pre frame) h0 ==>
;           (forall (pure_result: Prims.unit).
;               (PulseCore.Heap.interp (PulseCore.Heap.star pre frame) h0 ==>
;                 PulseCore.Heap.interp pre h0 /\ PulseCore.Heap.interp frame h0) ==>
;               (PulseCore.Heap.interp (PulseCore.Heap.star pre frame) h0 ==>
;                 PulseCore.Heap.interp pre h0) /\
;               (forall (any_result: PulseCore.Heap.full_hheap (PulseCore.Heap.star pre frame)).
;                   h0 == any_result ==>
;                   (forall (any_result: x: a & PulseCore.Heap.full_hheap (post x)).
;                       f h0 == any_result ==>
;                       (forall (b: a) (b: PulseCore.Heap.full_hheap (post b)).
;                           any_result == (| b, b |) ==>
;                           PulseCore.Heap.interp (post b) b /\
;                           (forall (pure_result: Prims.unit).
;                               PulseCore.Heap.interp (post b) b ==>
;                               PulseCore.Heap.interp (PulseCore.Heap.star (post b) frame) b /\
;                               (forall (pure_result: Prims.unit).
;                                   PulseCore.Heap.interp (PulseCore.Heap.star (post b) frame) b ==>
;                                   (forall (frame': PulseCore.Heap.slprop).
;                                       (PulseCore.Heap.interp (PulseCore.Heap.star pre frame) h0 /\
;                                         PulseCore.Heap.full_heap_pred h0 ==>
;                                         PulseCore.Heap.full_heap_pred h0) /\
;                                       (forall (any_result:
;                                           PulseCore.Heap.full_hheap (PulseCore.Heap.star pre frame))
;                                         .
;                                           h0 == any_result ==>
;                                           PulseCore.Heap.interp (post b) b /\
;                                           PulseCore.Heap.full_heap_pred b ==>
;                                           PulseCore.Heap.full_heap_pred b)) /\
;                                   (forall (any_result:
;                                       (_: PulseCore.Heap.slprop -> Prims.GTot Prims.prop)).
;                                       (fun frame' ->
;                                           PulseCore.Heap.frame_related_heaps h0
;                                             b
;                                             pre
;                                             (post b)
;                                             frame'
;                                             immut) ==
;                                       any_result ==>
;                                       (forall (any_result: Prims.prop).
;                                           (forall (frame': PulseCore.Heap.slprop).
;                                               PulseCore.Heap.frame_related_heaps h0
;                                                 b
;                                                 pre
;                                                 (post b)
;                                                 frame'
;                                                 immut) ==
;                                           any_result ==>
;                                           (forall (frame': PulseCore.Heap.slprop).
;                                               PulseCore.Heap.frame_related_heaps h0
;                                                 b
;                                                 pre
;                                                 (post b)
;                                                 frame'
;                                                 immut) /\
;                                           (forall (pure_result: Prims.unit).
;                                               (forall (frame': PulseCore.Heap.slprop).
;                                                   PulseCore.Heap.frame_related_heaps h0
;                                                     b
;                                                     pre
;                                                     (post b)
;                                                     frame'
;                                                     immut) ==>
;                                               (forall (frame': PulseCore.Heap.slprop).
;                                                   (* - Could not prove post-condition *)
;                                                   forall (pure_result: Prims.unit).
;                                                     PulseCore.Heap.equiv (PulseCore.Heap.star pre
;                                                           (PulseCore.Heap.star frame frame'))
;                                                       (PulseCore.Heap.star (PulseCore.Heap.star pre
;                                                               frame)
;                                                           frame') ==>
;                                                     (forall (pure_result: Prims.unit).
;                                                         PulseCore.Heap.equiv (PulseCore.Heap.star (post
;                                                                   b)
;                                                               (PulseCore.Heap.star frame frame'))
;                                                           (PulseCore.Heap.star (PulseCore.Heap.star (
;                                                                     post b)
;                                                                   frame)
;                                                               frame') ==>
;                                                         PulseCore.Heap.interp (PulseCore.Heap.star (PulseCore.Heap.star
;                                                                   pre
;                                                                   frame)
;                                                               frame')
;                                                           h0 ==>
;                                                         PulseCore.Heap.interp (PulseCore.Heap.star (PulseCore.Heap.star
;                                                                   (post b)
;                                                                   frame)
;                                                               frame')
;                                                           b)) /\
;                                               (forall (any_result:
;                                                   (x: PulseCore.Heap.slprop
;                                                       -> Prims.squash (PulseCore.Heap.interp (PulseCore.Heap.star
;                                                                   (PulseCore.Heap.star pre frame)
;                                                                   x)
;                                                               h0 ==>
;                                                             PulseCore.Heap.interp (PulseCore.Heap.star
;                                                                   (PulseCore.Heap.star (post b)
;                                                                       frame)
;                                                                   x)
;                                                               b)))
;                                                   (any_result:
;                                                   Prims.squash (forall (x: PulseCore.Heap.slprop).
;                                                         PulseCore.Heap.interp (PulseCore.Heap.star (PulseCore.Heap.star
;                                                                   pre
;                                                                   frame)
;                                                               x)
;                                                           h0 ==>
;                                                         PulseCore.Heap.interp (PulseCore.Heap.star (PulseCore.Heap.star
;                                                                   (post b)
;                                                                   frame)
;                                                               x)
;                                                           b))
;                                                   (any_result:
;                                                   Prims.squash (forall (x: PulseCore.Heap.slprop).
;                                                         PulseCore.Heap.interp (PulseCore.Heap.star (PulseCore.Heap.star
;                                                                   pre
;                                                                   frame)
;                                                               x)
;                                                           h0 ==>
;                                                         PulseCore.Heap.interp (PulseCore.Heap.star (PulseCore.Heap.star
;                                                                   (post b)
;                                                                   frame)
;                                                               x)
;                                                           b)).
;                                                   (PulseCore.Heap.interp (post b) b ==>
;                                                     PulseCore.Heap.interp (PulseCore.Heap.star (post
;                                                               b)
;                                                           frame)
;                                                       b) /\
;                                                   (forall (any_result:
;                                                       PulseCore.Heap.full_hheap (post b)).
;                                                       b == any_result ==>
;                                                       (forall (any_result:
;                                                           x: a &
;                                                           PulseCore.Heap.full_hheap (PulseCore.Heap.star
;                                                                 (post x)
;                                                                 frame)).
;                                                           any_result ==
;                                                           (let (| x , h1 |) = f h0 in
;                                                             (| x, h1 |)) ==>
;                                                           (forall (return_val:
;                                                               x: a &
;                                                               PulseCore.Heap.full_hheap (PulseCore.Heap.star
;                                                                     (post x)
;                                                                     frame)).
;                                                               return_val == any_result ==>
;                                                               p return_val))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let frame’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___59))
       (HasType @x1 Prims.bool)
       (HasType @x2 (PulseCore.Heap.slprop uu___60))
       (HasType @x3 (Tm_arrow_ada200d99071a6efc8d933c91b58b623 @x0 uu___60 uu___59))
       (HasType @x4 (PulseCore.Heap.slprop uu___60))
       (HasType @x5 (PulseCore.Heap.action uu___60 uu___59 @x1 @x2 @x0 @x3)))
      ;; def=PulseCore.Heap.fst(1210,3-1229,34); use=PulseCore.Heap.fst(1210,3-1229,34)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (PulseCore.Heap.full_hheap uu___60 (PulseCore.Heap.star uu___60 @x2 @x4)))
         ;; def=Prims.fst(373,4-373,44); use=PulseCore.Heap.fst(1210,3-1229,34)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType
              @x7
              (Prims.pure_post
               (U_max uu___59 (U_succ uu___60))
               (Prims.dtuple2
                uu___59
                (U_succ uu___60)
                @x0
                (Tm_abs_cb47d2957fc9f3acf5cfaf007f5acea2 @x0 uu___60 uu___59 @x3 @x4))))
             ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap.fst(1214,14-1227,25)
             (forall ((@x8 Term))
              (! (implies
                (and
                 (or
                  label_1
                  (HasType
                   @x8
                   (Prims.dtuple2
                    uu___59
                    (U_succ uu___60)
                    @x0
                    (Tm_abs_cb47d2957fc9f3acf5cfaf007f5acea2 @x0 uu___60 uu___59 @x3 @x4))))
                 (let ((@lb9 @x8))
                  ;; def=PulseCore.Heap.fst(788,9-788,74); use=PulseCore.Heap.fst(1214,14-1227,25)
                  (forall ((@x10 Term))
                   (! (implies
                     (HasType @x10 (PulseCore.Heap.slprop uu___60))
                     ;; def=PulseCore.Heap.fst(788,24-788,73); use=PulseCore.Heap.fst(1214,14-1227,25)
                     (or
                      label_2
                      ;; def=PulseCore.Heap.fst(788,24-788,73); use=PulseCore.Heap.fst(1214,14-1227,25)
                      (Valid
                       ;; def=PulseCore.Heap.fst(788,24-788,73); use=PulseCore.Heap.fst(1214,14-1227,25)
                       (PulseCore.Heap.frame_related_heaps
                        uu___60
                        @x6
                        (Prims.Mkdtuple2_@_2 @lb9)
                        (PulseCore.Heap.star uu___60 @x2 @x4)
                        (PulseCore.Heap.star uu___60 (ApplyTT @x3 (Prims.Mkdtuple2_@_1 @lb9)) @x4)
                        @x10
                        @x1))))
                    :qid @query.4))))
                ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1214,14-1227,25)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1214,14-1227,25)
                 (ApplyTT @x7 @x8)))
               :pattern
                (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1214,14-1227,25)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1214,14-1227,25)
                  (ApplyTT @x7 @x8)))
               :qid @query.3)))
            ;; def=Prims.fst(409,29-409,97); use=PulseCore.Heap.fst(1214,14-1214,20)
            (and
             ;; def=PulseCore.Heap.fst(1214,21-1214,51); use=PulseCore.Heap.fst(1214,14-1214,20)
             (or
              label_3
              ;; def=PulseCore.Heap.fst(1214,21-1214,51); use=PulseCore.Heap.fst(1214,14-1214,20)
              (Valid
               ;; def=PulseCore.Heap.fst(1214,21-1214,51); use=PulseCore.Heap.fst(1214,14-1214,20)
               (PulseCore.Heap.interp uu___60 (PulseCore.Heap.star uu___60 @x2 @x4) @x6)))
             ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap.fst(1214,14-1214,20)
             (forall ((@x8 Term))
              (! (implies
                (and
                 (HasType @x8 Prims.unit)
                 ;; def=PulseCore.Heap.fst(1214,21-1214,51); use=PulseCore.Heap.fst(1214,14-1214,20)
                 (Valid
                  ;; def=PulseCore.Heap.fst(1214,21-1214,51); use=PulseCore.Heap.fst(1214,14-1214,20)
                  (PulseCore.Heap.interp uu___60 (PulseCore.Heap.star uu___60 @x2 @x4) @x6)))
                ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap.fst(1215,14-1215,25)
                (forall ((@x9 Term))
                 (! (implies
                   (and
                    (HasType @x9 Prims.unit)
                    ;; def=PulseCore.Heap.fsti(231,10-231,64); use=PulseCore.Heap.fst(1215,14-1215,25)
                    (implies
                     ;; def=PulseCore.Heap.fsti(231,12-231,33); use=PulseCore.Heap.fst(1215,14-1215,25)
                     (Valid
                      ;; def=PulseCore.Heap.fsti(231,12-231,33); use=PulseCore.Heap.fst(1215,14-1215,25)
                      (PulseCore.Heap.interp uu___60 (PulseCore.Heap.star uu___60 @x2 @x4) @x6))
                     ;; def=PulseCore.Heap.fsti(231,38-231,62); use=PulseCore.Heap.fst(1215,14-1215,25)
                     (and
                      ;; def=PulseCore.Heap.fsti(231,38-231,48); use=PulseCore.Heap.fst(1215,14-1215,25)
                      (Valid
                       ;; def=PulseCore.Heap.fsti(231,38-231,48); use=PulseCore.Heap.fst(1215,14-1215,25)
                       (PulseCore.Heap.interp uu___60 @x2 @x6))
                      ;; def=PulseCore.Heap.fsti(231,52-231,62); use=PulseCore.Heap.fst(1215,14-1215,25)
                      (Valid
                       ;; def=PulseCore.Heap.fsti(231,52-231,62); use=PulseCore.Heap.fst(1215,14-1215,25)
                       (PulseCore.Heap.interp uu___60 @x4 @x6)))))
                   ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap.fst(1214,14-1227,25)
                   (and
                    (implies
                     ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1216,34-1216,36)
                     (Valid
                      ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1216,34-1216,36)
                      (PulseCore.Heap.interp uu___60 (PulseCore.Heap.star uu___60 @x2 @x4) @x6))
                     ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1216,34-1216,36)
                     (or
                      label_4
                      ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1216,34-1216,36)
                      (Valid
                       ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1216,34-1216,36)
                       (PulseCore.Heap.interp uu___60 @x2 @x6))))
                    ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap.fst(1214,14-1227,25)
                    (forall ((@x10 Term))
                     (! (implies
                       (and
                        (HasType
                         @x10
                         (PulseCore.Heap.full_hheap uu___60 (PulseCore.Heap.star uu___60 @x2 @x4)))
                        ;; def=PulseCore.Heap.fst(1214,14-1227,25); use=PulseCore.Heap.fst(1214,14-1227,25)
                        (= @x6 @x10))
                       ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap.fst(1214,14-1227,25)
                       (forall ((@x11 Term))
                        (! (implies
                          (and
                           (HasType
                            @x11
                            (Prims.dtuple2
                             uu___59
                             (U_succ uu___60)
                             @x0
                             (Tm_abs_d953a3405f1683da0c7c32990e0291d8 @x0 uu___60 uu___59 @x3)))
                           ;; def=PulseCore.Heap.fst(1216,18-1216,36); use=PulseCore.Heap.fst(1216,18-1216,36)
                           (= (ApplyTT @x5 @x6) @x11))
                          ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap.fst(1214,14-1227,25)
                          (forall ((@x12 Term))
                           (! (implies
                             (HasType @x12 @x0)
                             ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap.fst(1214,14-1227,25)
                             (forall ((@x13 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x13
                                  (PulseCore.Heap.full_hheap uu___60 (ApplyTT @x3 @x12)))
                                 ;; def=PulseCore.Heap.fst(1216,18-1216,29); use=PulseCore.Heap.fst(1216,18-1216,29)
                                 (=
                                  @x11
                                  (Prims.Mkdtuple2
                                   uu___59
                                   (U_succ uu___60)
                                   @x0
                                   (Tm_abs_d953a3405f1683da0c7c32990e0291d8 @x0 uu___60 uu___59 @x3)
                                   @x12
                                   @x13)))
                                ;; def=Prims.fst(409,29-409,97); use=PulseCore.Heap.fst(1217,14-1217,20)
                                (and
                                 ;; def=PulseCore.Heap.fst(1217,21-1217,41); use=PulseCore.Heap.fst(1217,14-1217,20)
                                 (or
                                  label_5
                                  ;; def=PulseCore.Heap.fst(1217,21-1217,41); use=PulseCore.Heap.fst(1217,14-1217,20)
                                  (Valid
                                   ;; def=PulseCore.Heap.fst(1217,21-1217,41); use=PulseCore.Heap.fst(1217,14-1217,20)
                                   (PulseCore.Heap.interp uu___60 (ApplyTT @x3 @x12) @x13)))
                                 ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap.fst(1217,14-1217,20)
                                 (forall ((@x14 Term))
                                  (! (implies
                                    (and
                                     (HasType @x14 Prims.unit)
                                     ;; def=PulseCore.Heap.fst(1217,21-1217,41); use=PulseCore.Heap.fst(1217,14-1217,20)
                                     (Valid
                                      ;; def=PulseCore.Heap.fst(1217,21-1217,41); use=PulseCore.Heap.fst(1217,14-1217,20)
                                      (PulseCore.Heap.interp uu___60 (ApplyTT @x3 @x12) @x13)))
                                    ;; def=Prims.fst(409,29-409,97); use=PulseCore.Heap.fst(1218,14-1218,20)
                                    (and
                                     ;; def=PulseCore.Heap.fst(1218,21-1218,54); use=PulseCore.Heap.fst(1218,14-1218,20)
                                     (or
                                      label_6
                                      ;; def=PulseCore.Heap.fst(1218,21-1218,54); use=PulseCore.Heap.fst(1218,14-1218,20)
                                      (Valid
                                       ;; def=PulseCore.Heap.fst(1218,21-1218,54); use=PulseCore.Heap.fst(1218,14-1218,20)
                                       (PulseCore.Heap.interp
                                        uu___60
                                        (PulseCore.Heap.star uu___60 (ApplyTT @x3 @x12) @x4)
                                        @x13)))
                                     ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap.fst(1218,14-1218,20)
                                     (forall ((@x15 Term))
                                      (! (implies
                                        (and
                                         (HasType @x15 Prims.unit)
                                         ;; def=PulseCore.Heap.fst(1218,21-1218,54); use=PulseCore.Heap.fst(1218,14-1218,20)
                                         (Valid
                                          ;; def=PulseCore.Heap.fst(1218,21-1218,54); use=PulseCore.Heap.fst(1218,14-1218,20)
                                          (PulseCore.Heap.interp
                                           uu___60
                                           (PulseCore.Heap.star uu___60 (ApplyTT @x3 @x12) @x4)
                                           @x13)))
                                        ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap.fst(1214,14-1227,25)
                                        (and
                                         ;; def=PulseCore.Heap.fst(1214,14-1227,25); use=PulseCore.Heap.fst(1214,14-1227,25)
                                         (forall ((@x16 Term))
                                          (! (implies
                                            (HasType @x16 (PulseCore.Heap.slprop uu___60))
                                            ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap.fst(1219,21-1219,89)
                                            (and
                                             (implies
                                              ;; def=PulseCore.Heap.fsti(190,39-387,49); use=PulseCore.Heap.fst(1219,57-1219,59)
                                              (and
                                               ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1219,57-1219,59)
                                               (Valid
                                                ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1219,57-1219,59)
                                                (PulseCore.Heap.interp
                                                 uu___60
                                                 (PulseCore.Heap.star uu___60 @x2 @x4)
                                                 @x6))
                                               ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fst(1219,57-1219,59)
                                               (Valid
                                                ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fst(1219,57-1219,59)
                                                (PulseCore.Heap.full_heap_pred uu___60 @x6)))
                                              ;; def=PulseCore.Heap.fsti(385,25-385,41); use=PulseCore.Heap.fst(1219,57-1219,59)
                                              (or
                                               label_7
                                               ;; def=PulseCore.Heap.fsti(385,25-385,41); use=PulseCore.Heap.fst(1219,57-1219,59)
                                               (Valid
                                                ;; def=PulseCore.Heap.fsti(385,25-385,41); use=PulseCore.Heap.fst(1219,57-1219,59)
                                                (PulseCore.Heap.full_heap_pred uu___60 @x6))))
                                             ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap.fst(1219,21-1219,89)
                                             (forall ((@x17 Term))
                                              (! (implies
                                                (and
                                                 (HasType
                                                  @x17
                                                  (PulseCore.Heap.full_hheap
                                                   uu___60
                                                   (PulseCore.Heap.star uu___60 @x2 @x4)))
                                                 ;; def=PulseCore.Heap.fsti(442,25-442,27); use=PulseCore.Heap.fst(1219,21-1219,89)
                                                 (= @x6 @x17)
                                                 ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1219,60-1219,62)
                                                 (Valid
                                                  ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1219,60-1219,62)
                                                  (PulseCore.Heap.interp
                                                   uu___60
                                                   (ApplyTT @x3 @x12)
                                                   @x13))
                                                 ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fst(1219,60-1219,62)
                                                 (Valid
                                                  ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fst(1219,60-1219,62)
                                                  (PulseCore.Heap.full_heap_pred uu___60 @x13)))
                                                ;; def=PulseCore.Heap.fsti(385,25-385,41); use=PulseCore.Heap.fst(1219,60-1219,62)
                                                (or
                                                 label_8
                                                 ;; def=PulseCore.Heap.fsti(385,25-385,41); use=PulseCore.Heap.fst(1219,60-1219,62)
                                                 (Valid
                                                  ;; def=PulseCore.Heap.fsti(385,25-385,41); use=PulseCore.Heap.fst(1219,60-1219,62)
                                                  (PulseCore.Heap.full_heap_pred uu___60 @x13))))
                                               :qid @query.14))))
                                           :qid @query.13))
                                         ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap.fst(1214,14-1227,25)
                                         (forall ((@x16 Term))
                                          (! (implies
                                            (and
                                             (HasType
                                              @x16
                                              (Tm_arrow_d1141e7ff956ae2b992be6a4e23f49b2 uu___60))
                                             ;; def=Prims.fst(264,55-264,56); use=PulseCore.Heap.fst(1214,14-1227,25)
                                             (=
                                              (Tm_abs_7d67744f85ec1608c2c83cab8c2bf78c
                                               uu___60
                                               @x6
                                               @x13
                                               @x2
                                               @x3
                                               @x12
                                               @x1)
                                              @x16))
                                            ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap.fst(1214,14-1227,25)
                                            (forall ((@x17 Term))
                                             (! (implies
                                               (and
                                                (HasType @x17 Prims.prop)
                                                ;; def=Prims.fst(620,13-620,14); use=PulseCore.Heap.fst(1214,14-1227,25)
                                                (=
                                                 (Prims.l_Forall
                                                  (U_succ uu___60)
                                                  (PulseCore.Heap.slprop uu___60)
                                                  (Tm_abs_7d67744f85ec1608c2c83cab8c2bf78c
                                                   uu___60
                                                   @x6
                                                   @x13
                                                   @x2
                                                   @x3
                                                   @x12
                                                   @x1))
                                                 @x17))
                                               ;; def=Prims.fst(409,29-409,97); use=PulseCore.Heap.fst(1219,14-1219,20)
                                               (and
                                                ;; def=PulseCore.Heap.fst(1219,21-1219,89); use=PulseCore.Heap.fst(1219,14-1219,20)
                                                (forall ((@x18 Term))
                                                 (! (implies
                                                   (HasType @x18 (PulseCore.Heap.slprop uu___60))
                                                   ;; def=PulseCore.Heap.fst(1219,37-1219,88); use=PulseCore.Heap.fst(1219,14-1219,20)
                                                   (or
                                                    label_9
                                                    ;; def=PulseCore.Heap.fst(1219,37-1219,88); use=PulseCore.Heap.fst(1219,14-1219,20)
                                                    (Valid
                                                     ;; def=PulseCore.Heap.fst(1219,37-1219,88); use=PulseCore.Heap.fst(1219,14-1219,20)
                                                     (PulseCore.Heap.frame_related_heaps
                                                      uu___60
                                                      @x6
                                                      @x13
                                                      @x2
                                                      (ApplyTT @x3 @x12)
                                                      @x18
                                                      @x1))))
                                                  :qid @query.17))
                                                ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap.fst(1219,14-1219,20)
                                                (forall ((@x18 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType @x18 Prims.unit)
                                                    ;; def=PulseCore.Heap.fst(1219,21-1219,89); use=PulseCore.Heap.fst(1219,14-1219,20)
                                                    (forall ((@x19 Term))
                                                     (! (implies
                                                       (HasType @x19 (PulseCore.Heap.slprop uu___60))
                                                       ;; def=PulseCore.Heap.fst(1219,37-1219,88); use=PulseCore.Heap.fst(1219,14-1219,20)
                                                       (Valid
                                                        ;; def=PulseCore.Heap.fst(1219,37-1219,88); use=PulseCore.Heap.fst(1219,14-1219,20)
                                                        (PulseCore.Heap.frame_related_heaps
                                                         uu___60
                                                         @x6
                                                         @x13
                                                         @x2
                                                         (ApplyTT @x3 @x12)
                                                         @x19
                                                         @x1)))
                                                      :qid @query.19)))
                                                   ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap.fst(1214,14-1227,25)
                                                   (and
                                                    ;; def=PulseCore.Heap.fst(1214,14-1227,25); use=PulseCore.Heap.fst(1214,14-1227,25)
                                                    (forall ((@x19 Term))
                                                     (! (implies
                                                       (HasType @x19 (PulseCore.Heap.slprop uu___60))
                                                       ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap.fst(1224,16-1224,32)
                                                       (forall ((@x20 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType @x20 Prims.unit)
                                                           ;; def=PulseCore.Heap.fsti(354,12-358,5); use=PulseCore.Heap.fst(1224,16-1224,32)
                                                           (Valid
                                                            ;; def=PulseCore.Heap.fsti(354,12-358,5); use=PulseCore.Heap.fst(1224,16-1224,32)
                                                            (PulseCore.Heap.equiv
                                                             uu___60
                                                             (PulseCore.Heap.star
                                                              uu___60
                                                              @x2
                                                              (PulseCore.Heap.star uu___60 @x4 @x19))
                                                             (PulseCore.Heap.star
                                                              uu___60
                                                              (PulseCore.Heap.star uu___60 @x2 @x4)
                                                              @x19))))
                                                          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap.fst(1225,16-1225,32)
                                                          (forall ((@x21 Term))
                                                           (! (implies
                                                             (and
                                                              (HasType @x21 Prims.unit)
                                                              ;; def=PulseCore.Heap.fsti(354,12-358,5); use=PulseCore.Heap.fst(1225,16-1225,32)
                                                              (Valid
                                                               ;; def=PulseCore.Heap.fsti(354,12-358,5); use=PulseCore.Heap.fst(1225,16-1225,32)
                                                               (PulseCore.Heap.equiv
                                                                uu___60
                                                                (PulseCore.Heap.star
                                                                 uu___60
                                                                 (ApplyTT @x3 @x12)
                                                                 (PulseCore.Heap.star
                                                                  uu___60
                                                                  @x4
                                                                  @x19))
                                                                (PulseCore.Heap.star
                                                                 uu___60
                                                                 (PulseCore.Heap.star
                                                                  uu___60
                                                                  (ApplyTT @x3 @x12)
                                                                  @x4)
                                                                 @x19)))
                                                              ;; def=PulseCore.Heap.fst(1221,21-1221,65); use=PulseCore.Heap.fst(1225,16-1225,54)
                                                              (Valid
                                                               ;; def=PulseCore.Heap.fst(1221,21-1221,65); use=PulseCore.Heap.fst(1225,16-1225,54)
                                                               (PulseCore.Heap.interp
                                                                uu___60
                                                                (PulseCore.Heap.star
                                                                 uu___60
                                                                 (PulseCore.Heap.star
                                                                  uu___60
                                                                  @x2
                                                                  @x4)
                                                                 @x19)
                                                                @x6)))
                                                             ;; def=PulseCore.Heap.fst(1222,21-1222,68); use=PulseCore.Heap.fst(1225,16-1225,54)
                                                             (or
                                                              label_10
                                                              ;; def=PulseCore.Heap.fst(1222,21-1222,68); use=PulseCore.Heap.fst(1225,16-1225,54)
                                                              (Valid
                                                               ;; def=PulseCore.Heap.fst(1222,21-1222,68); use=PulseCore.Heap.fst(1225,16-1225,54)
                                                               (PulseCore.Heap.interp
                                                                uu___60
                                                                (PulseCore.Heap.star
                                                                 uu___60
                                                                 (PulseCore.Heap.star
                                                                  uu___60
                                                                  (ApplyTT @x3 @x12)
                                                                  @x4)
                                                                 @x19)
                                                                @x13))))
                                                            :qid @query.22)))
                                                         :qid @query.21)))
                                                      :qid @query.20))
                                                    ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap.fst(1214,14-1227,25)
                                                    (forall ((@x19 Term))
                                                     (! (implies
                                                       (HasType
                                                        @x19
                                                        (Tm_arrow_614fd6488f5c1be0fb0f1001b6c8bca9
                                                         uu___60
                                                         @x2
                                                         @x4
                                                         @x6
                                                         @x3
                                                         @x12
                                                         @x13))
                                                       ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap.fst(1214,14-1227,25)
                                                       (forall ((@x20 Term))
                                                        (! (implies
                                                          (HasType
                                                           @x20
                                                           (Tm_refine_684f3538ac6addb78af4ac93d54e297a
                                                            uu___60
                                                            @x2
                                                            @x4
                                                            @x6
                                                            @x3
                                                            @x12
                                                            @x13))
                                                          ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap.fst(1214,14-1227,25)
                                                          (forall ((@x21 Term))
                                                           (! (implies
                                                             (HasType
                                                              @x21
                                                              (Tm_refine_684f3538ac6addb78af4ac93d54e297a
                                                               uu___60
                                                               @x2
                                                               @x4
                                                               @x6
                                                               @x3
                                                               @x12
                                                               @x13))
                                                             ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap.fst(1214,14-1227,25)
                                                             (and
                                                              (implies
                                                               ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1227,20-1227,22)
                                                               (Valid
                                                                ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1227,20-1227,22)
                                                                (PulseCore.Heap.interp
                                                                 uu___60
                                                                 (ApplyTT @x3 @x12)
                                                                 @x13))
                                                               ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1227,20-1227,22)
                                                               (or
                                                                label_11
                                                                ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1227,20-1227,22)
                                                                (Valid
                                                                 ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1227,20-1227,22)
                                                                 (PulseCore.Heap.interp
                                                                  uu___60
                                                                  (PulseCore.Heap.star
                                                                   uu___60
                                                                   (ApplyTT @x3 @x12)
                                                                   @x4)
                                                                  @x13))))
                                                              ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap.fst(1214,14-1227,25)
                                                              (forall ((@x22 Term))
                                                               (! (implies
                                                                 (and
                                                                  (HasType
                                                                   @x22
                                                                   (PulseCore.Heap.full_hheap
                                                                    uu___60
                                                                    (ApplyTT @x3 @x12)))
                                                                  ;; def=Prims.fst(472,25-472,27); use=PulseCore.Heap.fst(1214,14-1227,25)
                                                                  (= @x13 @x22))
                                                                 ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap.fst(1214,14-1227,25)
                                                                 (forall ((@x23 Term))
                                                                  (! (implies
                                                                    (and
                                                                     (HasType
                                                                      @x23
                                                                      (Prims.dtuple2
                                                                       uu___59
                                                                       (U_succ uu___60)
                                                                       @x0
                                                                       (Tm_abs_cb47d2957fc9f3acf5cfaf007f5acea2
                                                                        @x0
                                                                        uu___60
                                                                        uu___59
                                                                        @x3
                                                                        @x4)))
                                                                     ;; def=PulseCore.Heap.fst(784,7-1227,25); use=PulseCore.Heap.fst(1214,14-1227,25)
                                                                     (=
                                                                      @x23
                                                                      (let
                                                                        ((@lb24 (ApplyTT @x5 @x6)))
                                                                       (Prims.Mkdtuple2
                                                                        uu___59
                                                                        (U_succ uu___60)
                                                                        @x0
                                                                        (Tm_abs_cb47d2957fc9f3acf5cfaf007f5acea2
                                                                         @x0
                                                                         uu___60
                                                                         uu___59
                                                                         @x3
                                                                         @x4)
                                                                        (Prims.Mkdtuple2_@_1 @lb24)
                                                                        (Prims.Mkdtuple2_@_2 @lb24)))))
                                                                    ;; def=Prims.fst(322,2-322,58); use=PulseCore.Heap.fst(1210,3-1229,34)
                                                                    (forall ((@x24 Term))
                                                                     (! (implies
                                                                       (and
                                                                        (HasType
                                                                         @x24
                                                                         (Prims.dtuple2
                                                                          uu___59
                                                                          (U_succ uu___60)
                                                                          @x0
                                                                          (Tm_abs_cb47d2957fc9f3acf5cfaf007f5acea2
                                                                           @x0
                                                                           uu___60
                                                                           uu___59
                                                                           @x3
                                                                           @x4)))
                                                                        ;; def=Prims.fst(322,26-322,41); use=PulseCore.Heap.fst(1210,3-1229,34)
                                                                        (= @x24 @x23))
                                                                       ;; def=Prims.fst(322,46-322,58); use=PulseCore.Heap.fst(1210,3-1229,34)
                                                                       (Valid
                                                                        ;; def=Prims.fst(322,46-322,58); use=PulseCore.Heap.fst(1210,3-1229,34)
                                                                        (ApplyTT @x7 @x24)))
                                                                      :qid @query.28)))
                                                                   :qid @query.27)))
                                                                :qid @query.26))))
                                                            :qid @query.25)))
                                                         :qid @query.24)))
                                                      :qid @query.23))))
                                                  :qid @query.18))))
                                              :qid @query.16)))
                                           :qid @query.15))))
                                       :qid @query.12))))
                                   :qid @query.11))))
                               :qid @query.10)))
                            :qid @query.9)))
                         :qid @query.8)))
                      :qid @query.7))))
                  :qid @query.6)))
               :qid @query.5))))
           :qid @query.2)))
        :qid @query.1)))
     :qid @query)))
  :named @query))
(set-option :rlimit 10000000)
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

; QUERY ID: (PulseCore.Heap.frame, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.Heap.immut_heap (Dummy_sort) Term)
; x: unit -> Prims.GTot Type
(declare-fun Tm_arrow_1cd1c856bba9aa46862c17eefede6f24 (Universe) Term)
; interpretation_Tm_arrow_1cd1c856bba9aa46862c17eefede6f24
;;; Fact-ids: Name PulseCore.Heap.upd_gen; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(923,28-923,32); use=PulseCore.Heap.fst(923,28-929,17)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1cd1c856bba9aa46862c17eefede6f24 @u1))
     (and
      ;; def=PulseCore.Heap.fst(923,28-923,32); use=PulseCore.Heap.fst(923,28-929,17)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 Prims.unit) (HasType (ApplyTT @x0 @x2) (Tm_type (U_succ @u1))))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Heap_interpretation_Tm_arrow_1cd1c856bba9aa46862c17eefede6f24.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1cd1c856bba9aa46862c17eefede6f24 @u1)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_1cd1c856bba9aa46862c17eefede6f24))
  :named PulseCore.Heap_interpretation_Tm_arrow_1cd1c856bba9aa46862c17eefede6f24))
; Equation for PulseCore.Heap.immut_heap
;;; Fact-ids: Name PulseCore.Heap.immut_heap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(405,4-405,14); use=PulseCore.Heap.fsti(405,4-405,14)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=PulseCore.Heap.fsti(405,4-405,14); use=PulseCore.Heap.fsti(405,4-405,14)
     (PulseCore.Heap.immut_heap @u0)
     (BoxBool true))
    :pattern
     (;; def=PulseCore.Heap.fsti(405,4-405,14); use=PulseCore.Heap.fsti(405,4-405,14)
      (PulseCore.Heap.immut_heap @u0))
    :qid equation_PulseCore.Heap.immut_heap))
  :named equation_PulseCore.Heap.immut_heap))
; kinding_Tm_arrow_1cd1c856bba9aa46862c17eefede6f24
;;; Fact-ids: Name PulseCore.Heap.upd_gen; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(923,28-923,32); use=PulseCore.Heap.fst(923,28-929,17)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_1cd1c856bba9aa46862c17eefede6f24 @u0) (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType (Tm_arrow_1cd1c856bba9aa46862c17eefede6f24 @u0) (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_1cd1c856bba9aa46862c17eefede6f24))
  :named kinding_Tm_arrow_1cd1c856bba9aa46862c17eefede6f24))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.immut_heap; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(405,4-405,14); use=PulseCore.Heap.fsti(405,4-405,14)
  (forall ((@u0 Dummy_sort))
   (! (HasType (PulseCore.Heap.immut_heap @u0) Prims.bool)
    :pattern ((PulseCore.Heap.immut_heap @u0))
    :qid typing_PulseCore.Heap.immut_heap))
  :named typing_PulseCore.Heap.immut_heap))
(push) ;; push{1
; universe local constant
(declare-fun uu___219 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_3826b969c9bd8056b7b2c7a0e21c41ff (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fst(1232,37-1232,85); use=PulseCore.Heap.fst(1232,37-1232,85)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3826b969c9bd8056b7b2c7a0e21c41ff @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3826b969c9bd8056b7b2c7a0e21c41ff @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3826b969c9bd8056b7b2c7a0e21c41ff))
  :named refinement_kinding_Tm_refine_3826b969c9bd8056b7b2c7a0e21c41ff))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fst(1232,37-1232,85); use=PulseCore.Heap.fst(1232,37-1232,85)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3826b969c9bd8056b7b2c7a0e21c41ff @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=PulseCore.Heap.fst(1232,37-1232,85)
      (not
       ;; def=Prims.fst(409,29-409,97); use=PulseCore.Heap.fst(1232,37-1232,42)
       (and
        ;; def=PulseCore.Heap.fst(1232,53-1232,63); use=PulseCore.Heap.fst(1232,37-1232,42)
        (Valid
         ;; def=PulseCore.Heap.fst(1232,53-1232,63); use=PulseCore.Heap.fst(1232,37-1232,42)
         (PulseCore.Heap.interp @u2 @x3 @x4))
        ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap.fst(1232,37-1232,42)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.unit)
            ;; def=PulseCore.Heap.fst(1232,74-1232,84); use=PulseCore.Heap.fst(1232,37-1232,42)
            (Valid
             ;; def=PulseCore.Heap.fst(1232,74-1232,84); use=PulseCore.Heap.fst(1232,37-1232,42)
             (PulseCore.Heap.interp @u2 @x5 @x4)))
           ;; def=Prims.fst(588,86-588,93); use=PulseCore.Heap.fst(1232,37-1232,85)
           (not
            ;; def=Prims.fst(588,86-588,93); use=PulseCore.Heap.fst(1232,37-1232,85)
            (= @x6 @x1)))
          :qid refinement_interpretation_Tm_refine_3826b969c9bd8056b7b2c7a0e21c41ff.1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3826b969c9bd8056b7b2c7a0e21c41ff @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3826b969c9bd8056b7b2c7a0e21c41ff))
  :named refinement_interpretation_Tm_refine_3826b969c9bd8056b7b2c7a0e21c41ff))
; haseq for Tm_refine_3826b969c9bd8056b7b2c7a0e21c41ff
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fst(1232,37-1232,85); use=PulseCore.Heap.fst(1232,37-1232,85)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3826b969c9bd8056b7b2c7a0e21c41ff @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3826b969c9bd8056b7b2c7a0e21c41ff @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3826b969c9bd8056b7b2c7a0e21c41ff))
  :named haseqTm_refine_3826b969c9bd8056b7b2c7a0e21c41ff))
; h: heap -> Lemma (requires interp p h) (ensures interp q h)
(declare-fun Tm_arrow_3305bf078020bb4b2c8fd8b1eca9d21b (Universe Term Term) Term)
; kinding_Tm_arrow_3305bf078020bb4b2c8fd8b1eca9d21b
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fst(1232,29-1232,85); use=PulseCore.Heap.fst(1232,29-1232,85)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_3305bf078020bb4b2c8fd8b1eca9d21b @u0 @x1 @x2) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_arrow_3305bf078020bb4b2c8fd8b1eca9d21b @u0 @x1 @x2) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_3305bf078020bb4b2c8fd8b1eca9d21b))
  :named kinding_Tm_arrow_3305bf078020bb4b2c8fd8b1eca9d21b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fst(1232,29-1232,85); use=PulseCore.Heap.fst(1232,29-1232,85)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_3305bf078020bb4b2c8fd8b1eca9d21b @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_3305bf078020bb4b2c8fd8b1eca9d21b @u2 @x3 @x4)))
    :qid PulseCore.Heap_pre_typing_Tm_arrow_3305bf078020bb4b2c8fd8b1eca9d21b))
  :named PulseCore.Heap_pre_typing_Tm_arrow_3305bf078020bb4b2c8fd8b1eca9d21b))
; interpretation_Tm_arrow_3305bf078020bb4b2c8fd8b1eca9d21b
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fst(1232,29-1232,85); use=PulseCore.Heap.fst(1232,29-1232,85)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3305bf078020bb4b2c8fd8b1eca9d21b @u1 @x2 @x3))
     (and
      ;; def=PulseCore.Heap.fst(1232,29-1232,85); use=PulseCore.Heap.fst(1232,29-1232,85)
      (forall ((@x4 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=PulseCore.Heap.fst(1232,37-1232,42)
          (Valid
           ;; def=PulseCore.Heap.fst(1232,53-1232,63); use=PulseCore.Heap.fst(1232,37-1232,42)
           (PulseCore.Heap.interp @u1 @x2 @x4))
          (HasType @x4 (PulseCore.Heap.heap @u1)))
         (HasType (ApplyTT @x0 @x4) (Tm_refine_3826b969c9bd8056b7b2c7a0e21c41ff @u1 @x2 @x4 @x3)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.Heap_interpretation_Tm_arrow_3305bf078020bb4b2c8fd8b1eca9d21b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3305bf078020bb4b2c8fd8b1eca9d21b @u1 @x2 @x3)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_3305bf078020bb4b2c8fd8b1eca9d21b))
  :named PulseCore.Heap_interpretation_Tm_arrow_3305bf078020bb4b2c8fd8b1eca9d21b))

(declare-fun Tm_abs_897d6a10b970704202679085165246c5 (Universe Term) Term)
; typing_Tm_abs_897d6a10b970704202679085165246c5
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fst(785,8-785,26); use=PulseCore.Heap.fst(1237,10-1238,21)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_897d6a10b970704202679085165246c5 @u0 @x1)
     (Tm_arrow_1cd1c856bba9aa46862c17eefede6f24 @u0))
    :pattern ((Tm_abs_897d6a10b970704202679085165246c5 @u0 @x1))
    :qid typing_Tm_abs_897d6a10b970704202679085165246c5))
  :named typing_Tm_abs_897d6a10b970704202679085165246c5))
; interpretation_Tm_abs_897d6a10b970704202679085165246c5
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fst(785,8-785,26); use=PulseCore.Heap.fst(1237,10-1238,21)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_897d6a10b970704202679085165246c5 @u1 @x2) @x0)
     (PulseCore.Heap.full_hheap @u1 @x2))
    :pattern ((ApplyTT (Tm_abs_897d6a10b970704202679085165246c5 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_897d6a10b970704202679085165246c5))
  :named interpretation_Tm_abs_897d6a10b970704202679085165246c5))








; Encoding query formula : forall (p: PulseCore.Heap.slprop)
;   (q: PulseCore.Heap.slprop)
;   (proof:
;   (h: PulseCore.Heap.heap
;       -> FStar.Pervasives.Lemma (requires PulseCore.Heap.interp p h)
;           (ensures PulseCore.Heap.interp q h))).
;   (* - Could not prove post-condition *)
;   forall (h: PulseCore.Heap.full_hheap p).
;     (* - Could not prove post-condition *)
;     forall (p: Prims.pure_post (x: Prims.unit & PulseCore.Heap.full_hheap q)).
;       (forall (pure_result: x: Prims.unit & PulseCore.Heap.full_hheap q).
;           (let (| _ , m1 |) = pure_result in
;             forall (frame: PulseCore.Heap.slprop).
;               PulseCore.Heap.frame_related_heaps h m1 p q frame PulseCore.Heap.immut_heap) ==>
;           p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           (forall (x: PulseCore.Heap.heap). PulseCore.Heap.interp p x ==> PulseCore.Heap.interp q x) ==>
;           (PulseCore.Heap.interp p h ==> PulseCore.Heap.interp q h) /\
;           (forall (any_result: PulseCore.Heap.full_hheap p).
;               h == any_result ==>
;               (forall (any_result: x: Prims.unit & PulseCore.Heap.full_hheap q).
;                   any_result == (| (), h |) ==>
;                   (forall (return_val: x: Prims.unit & PulseCore.Heap.full_hheap q).
;                       return_val == any_result ==> p return_val))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let change_slprop’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (PulseCore.Heap.slprop uu___219))
       (HasType @x1 (PulseCore.Heap.slprop uu___219))
       (HasType @x2 (Tm_arrow_3305bf078020bb4b2c8fd8b1eca9d21b uu___219 @x0 @x1)))
      ;; def=PulseCore.Heap.fst(1234,3-1240,34); use=PulseCore.Heap.fst(1234,3-1240,34)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (PulseCore.Heap.full_hheap uu___219 @x0))
         ;; def=Prims.fst(373,4-373,44); use=PulseCore.Heap.fst(1234,3-1240,34)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType
              @x4
              (Prims.pure_post
               (U_succ uu___219)
               (Prims.dtuple2
                U_zero
                (U_succ uu___219)
                Prims.unit
                (Tm_abs_897d6a10b970704202679085165246c5 uu___219 @x1))))
             ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap.fst(1237,10-1238,21)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (or
                  label_1
                  (HasType
                   @x5
                   (Prims.dtuple2
                    U_zero
                    (U_succ uu___219)
                    Prims.unit
                    (Tm_abs_897d6a10b970704202679085165246c5 uu___219 @x1))))
                 (let ((@lb6 @x5))
                  ;; def=PulseCore.Heap.fst(788,9-788,74); use=PulseCore.Heap.fst(1237,10-1238,21)
                  (forall ((@x7 Term))
                   (! (implies
                     (HasType @x7 (PulseCore.Heap.slprop uu___219))
                     ;; def=PulseCore.Heap.fst(788,24-788,73); use=PulseCore.Heap.fst(1237,10-1238,21)
                     (or
                      label_2
                      ;; def=PulseCore.Heap.fst(788,24-788,73); use=PulseCore.Heap.fst(1237,10-1238,21)
                      (Valid
                       ;; def=PulseCore.Heap.fst(788,24-788,73); use=PulseCore.Heap.fst(1237,10-1238,21)
                       (PulseCore.Heap.frame_related_heaps
                        uu___219
                        @x3
                        (Prims.Mkdtuple2_@_2 @lb6)
                        @x0
                        @x1
                        @x7
                        (PulseCore.Heap.immut_heap Dummy_value)))))
                    :qid @query.4))))
                ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1237,10-1238,21)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1237,10-1238,21)
                 (ApplyTT @x4 @x5)))
               :pattern
                (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1237,10-1238,21)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1237,10-1238,21)
                  (ApplyTT @x4 @x5)))
               :qid @query.3)))
            ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap.fst(1237,26-1237,38)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 Prims.unit)
                ;; def=FStar.Classical.fsti(197,12-197,32); use=PulseCore.Heap.fst(1237,26-1237,38)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 (PulseCore.Heap.heap uu___219))
                    ;; def=FStar.Classical.fsti(52,13-52,16); use=PulseCore.Heap.fst(1237,26-1237,38)
                    (Valid
                     ;; def=FStar.Classical.fsti(52,13-52,16); use=PulseCore.Heap.fst(1237,26-1237,38)
                     (PulseCore.Heap.interp uu___219 @x0 @x6)))
                   ;; def=FStar.Classical.fsti(52,21-52,24); use=PulseCore.Heap.fst(1237,26-1237,38)
                   (Valid
                    ;; def=FStar.Classical.fsti(52,21-52,24); use=PulseCore.Heap.fst(1237,26-1237,38)
                    (PulseCore.Heap.interp uu___219 @x1 @x6)))
                  :qid @query.6)))
               ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap.fst(1237,10-1238,21)
               (and
                (implies
                 ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1238,17-1238,18)
                 (Valid
                  ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1238,17-1238,18)
                  (PulseCore.Heap.interp uu___219 @x0 @x3))
                 ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1238,17-1238,18)
                 (or
                  label_3
                  ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1238,17-1238,18)
                  (Valid
                   ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1238,17-1238,18)
                   (PulseCore.Heap.interp uu___219 @x1 @x3))))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap.fst(1237,10-1238,21)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 (PulseCore.Heap.full_hheap uu___219 @x0))
                    ;; def=Prims.fst(472,25-472,27); use=PulseCore.Heap.fst(1237,10-1238,21)
                    (= @x3 @x6))
                   ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap.fst(1237,10-1238,21)
                   (forall ((@x7 Term))
                    (! (implies
                      (and
                       (HasType
                        @x7
                        (Prims.dtuple2
                         U_zero
                         (U_succ uu___219)
                         Prims.unit
                         (Tm_abs_897d6a10b970704202679085165246c5 uu___219 @x1)))
                       ;; def=PulseCore.Heap.fst(784,7-1238,21); use=PulseCore.Heap.fst(1237,10-1238,21)
                       (=
                        @x7
                        (Prims.Mkdtuple2
                         U_zero
                         (U_succ uu___219)
                         Prims.unit
                         (Tm_abs_897d6a10b970704202679085165246c5 uu___219 @x1)
                         Tm_unit
                         @x3)))
                      ;; def=Prims.fst(322,2-322,58); use=PulseCore.Heap.fst(1234,3-1240,34)
                      (forall ((@x8 Term))
                       (! (implies
                         (and
                          (HasType
                           @x8
                           (Prims.dtuple2
                            U_zero
                            (U_succ uu___219)
                            Prims.unit
                            (Tm_abs_897d6a10b970704202679085165246c5 uu___219 @x1)))
                          ;; def=Prims.fst(322,26-322,41); use=PulseCore.Heap.fst(1234,3-1240,34)
                          (= @x8 @x7))
                         ;; def=Prims.fst(322,46-322,58); use=PulseCore.Heap.fst(1234,3-1240,34)
                         (Valid
                          ;; def=Prims.fst(322,46-322,58); use=PulseCore.Heap.fst(1234,3-1240,34)
                          (ApplyTT @x4 @x8)))
                        :qid @query.9)))
                     :qid @query.8)))
                  :qid @query.7))))
              :qid @query.5)))
           :qid @query.2)))
        :qid @query.1)))
     :qid @query)))
  :named @query))
(set-option :rlimit 10000000)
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

; QUERY ID: (PulseCore.Heap.change_slprop, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.PCM.compatible (Universe Term Term Term Term) Term)
; Constructor
(declare-fun PulseCore.Heap.Addr (Term) Term)
; Projector
(declare-fun PulseCore.Heap.Addr_@_0 (Term) Term)
; Constructor
(declare-fun PulseCore.Heap.Null () Term)
; data constructor proxy: PulseCore.Heap.Null
(declare-fun PulseCore.Heap.Null@tok () Term)
(declare-fun PulseCore.Heap.__proj__Addr__item___0 (Term) Term)
; Constructor
(declare-fun PulseCore.Heap.core_ref () Term)
(declare-fun PulseCore.Heap.pts_to (Universe Term Term Term Term) Term)
(declare-fun PulseCore.Heap.pts_to@tok (Universe) Term)
(declare-fun PulseCore.Heap.pts_to_cell (Universe Term Term Term Term) Term)
(declare-fun PulseCore.Heap.ref (Universe Term Term) Term)
(declare-fun PulseCore.Heap.uu___is_Addr (Term) Term)
(declare-fun Tm_abs_69263fafa71511c10b4a9a6440abc9d5 (Universe Term Term Term Term) Term)
(declare-fun Tm_abs_a554333e41fe09d0a618a331aa416c78 (Term Universe Term Term Term) Term)
; r: ref a pcm -> v: a -> slprop
(declare-fun Tm_arrow_84f70be69b35cd994629105d22deef5f (Universe) Term)
(declare-fun Tm_refine_d049d55d718dadff07fbf2bce3c2a11f () Term)
; Discriminator definition
(define-fun is-PulseCore.Heap.Addr ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 192) (= __@x0 (PulseCore.Heap.Addr (PulseCore.Heap.Addr_@_0 __@x0)))))
; Discriminator definition
(define-fun is-PulseCore.Heap.Null ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 190) (= __@x0 PulseCore.Heap.Null)))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Heap.ptr; Namespace PulseCore.Heap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Heap.pts_to @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Heap.pts_to@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((PulseCore.Heap.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_6bb97e8a51c5ac9a2315eab285e03122))
  :named @kick_partial_app_6bb97e8a51c5ac9a2315eab285e03122))
; interpretation_Tm_arrow_84f70be69b35cd994629105d22deef5f
;;; Fact-ids: Name PulseCore.Heap.pts_to; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(67,26-212,66); use=PulseCore.Heap.fsti(212,51-212,52)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_84f70be69b35cd994629105d22deef5f @u1))
     (and
      ;; def=PulseCore.Heap.fsti(67,26-212,66); use=PulseCore.Heap.fsti(212,51-212,52)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.PCM.pcm @u1 @x2))
          (HasType @x4 (PulseCore.Heap.ref @u1 @x2 @x3))
          (HasType @x5 @x2))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)
          (PulseCore.Heap.slprop @u1)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid PulseCore.Heap_interpretation_Tm_arrow_84f70be69b35cd994629105d22deef5f.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Heap.fsti(67,26-212,66); use=PulseCore.Heap.fsti(212,51-212,52)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Heap_interpretation_Tm_arrow_84f70be69b35cd994629105d22deef5f.2))
      ;; def=PulseCore.Heap.fsti(67,26-212,66); use=PulseCore.Heap.fsti(212,51-212,52)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.Heap_interpretation_Tm_arrow_84f70be69b35cd994629105d22deef5f.3))
      ;; def=PulseCore.Heap.fsti(67,26-212,66); use=PulseCore.Heap.fsti(212,51-212,52)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.PCM.pcm @u1 @x2))
          (HasType @x4 (PulseCore.Heap.ref @u1 @x2 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid PulseCore.Heap_interpretation_Tm_arrow_84f70be69b35cd994629105d22deef5f.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_84f70be69b35cd994629105d22deef5f @u1)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_84f70be69b35cd994629105d22deef5f))
  :named PulseCore.Heap_interpretation_Tm_arrow_84f70be69b35cd994629105d22deef5f))
; Assumption: PulseCore.Heap.core_ref__uu___haseq
;;; Fact-ids: Name PulseCore.Heap.core_ref__uu___haseq; Namespace PulseCore.Heap
(assert
 (! (Valid (Prims.hasEq U_zero PulseCore.Heap.core_ref))
  :named assumption_PulseCore.Heap.core_ref__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Heap.core_ref; Namespace PulseCore.Heap; Name PulseCore.Heap.Null; Namespace PulseCore.Heap; Name PulseCore.Heap.Addr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(97,4-97,8); use=PulseCore.Heap.fst(97,4-97,8)
  (forall ((@x0 Term))
   (! (= 192 (Term_constr_id (PulseCore.Heap.Addr @x0)))
    :pattern ((PulseCore.Heap.Addr @x0))
    :qid constructor_distinct_PulseCore.Heap.Addr))
  :named constructor_distinct_PulseCore.Heap.Addr))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Heap.core_ref; Namespace PulseCore.Heap; Name PulseCore.Heap.Null; Namespace PulseCore.Heap; Name PulseCore.Heap.Addr; Namespace PulseCore.Heap
(assert
 (! (= 190 (Term_constr_id PulseCore.Heap.Null)) :named constructor_distinct_PulseCore.Heap.Null))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Heap.core_ref; Namespace PulseCore.Heap; Name PulseCore.Heap.Null; Namespace PulseCore.Heap; Name PulseCore.Heap.Addr; Namespace PulseCore.Heap
(assert
 (! (= 184 (Term_constr_id PulseCore.Heap.core_ref))
  :named constructor_distinct_PulseCore.Heap.core_ref))
; data constructor typing elim
;;; Fact-ids: Name PulseCore.Heap.core_ref; Namespace PulseCore.Heap; Name PulseCore.Heap.Null; Namespace PulseCore.Heap; Name PulseCore.Heap.Addr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(97,4-97,8); use=PulseCore.Heap.fst(97,4-97,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (PulseCore.Heap.Addr @x1) PulseCore.Heap.core_ref)
     (HasTypeFuel @u0 @x1 PulseCore.Heap.addr))
    :pattern ((HasTypeFuel (SFuel @u0) (PulseCore.Heap.Addr @x1) PulseCore.Heap.core_ref))
    :qid data_elim_PulseCore.Heap.Addr))
  :named data_elim_PulseCore.Heap.Addr))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Heap.core_ref; Namespace PulseCore.Heap; Name PulseCore.Heap.Null; Namespace PulseCore.Heap; Name PulseCore.Heap.Addr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(97,4-97,8); use=PulseCore.Heap.fst(97,4-97,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 PulseCore.Heap.addr)
     (HasTypeFuel @u0 (PulseCore.Heap.Addr @x1) PulseCore.Heap.core_ref))
    :pattern ((HasTypeFuel @u0 (PulseCore.Heap.Addr @x1) PulseCore.Heap.core_ref))
    :qid data_typing_intro_PulseCore.Heap.Addr@tok))
  :named data_typing_intro_PulseCore.Heap.Addr@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Heap.core_ref; Namespace PulseCore.Heap; Name PulseCore.Heap.Null; Namespace PulseCore.Heap; Name PulseCore.Heap.Addr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(96,4-96,8); use=PulseCore.Heap.fst(96,4-96,8)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 PulseCore.Heap.Null PulseCore.Heap.core_ref)
    :pattern ((HasTypeFuel @u0 PulseCore.Heap.Null PulseCore.Heap.core_ref))
    :qid data_typing_intro_PulseCore.Heap.Null@tok))
  :named data_typing_intro_PulseCore.Heap.Null@tok))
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
; Discriminator equation
;;; Fact-ids: Name PulseCore.Heap.uu___is_Addr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(97,4-97,8); use=PulseCore.Heap.fst(97,4-97,8)
  (forall ((@x0 Term))
   (! (= (PulseCore.Heap.uu___is_Addr @x0) (BoxBool (is-PulseCore.Heap.Addr @x0)))
    :pattern ((PulseCore.Heap.uu___is_Addr @x0))
    :qid disc_equation_PulseCore.Heap.Addr))
  :named disc_equation_PulseCore.Heap.Addr))
; equality for proxy
;;; Fact-ids: Name PulseCore.Heap.core_ref; Namespace PulseCore.Heap; Name PulseCore.Heap.Null; Namespace PulseCore.Heap; Name PulseCore.Heap.Addr; Namespace PulseCore.Heap
(assert
 (! (= PulseCore.Heap.Null@tok PulseCore.Heap.Null) :named equality_tok_PulseCore.Heap.Null@tok))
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
; Equation for PulseCore.Heap.pts_to
;;; Fact-ids: Name PulseCore.Heap.pts_to; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(354,4-354,10); use=PulseCore.Heap.fst(354,4-354,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Heap.pts_to @u0 @x1 @x2 @x3 @x4)
     (PulseCore.Heap.as_slprop @u0 (Tm_abs_69263fafa71511c10b4a9a6440abc9d5 @u0 @x3 @x1 @x2 @x4)))
    :pattern ((PulseCore.Heap.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid equation_PulseCore.Heap.pts_to))
  :named equation_PulseCore.Heap.pts_to))
; Equation for PulseCore.Heap.pts_to_cell
;;; Fact-ids: Name PulseCore.Heap.pts_to_cell; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(342,4-342,15); use=PulseCore.Heap.fst(342,4-342,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Heap.pts_to_cell @u0 @x1 @x2 @x3 @x4)
     (let ((@lb5 @x4))
      (Prims.l_and
       (Prims.l_and
        (Prims.eq2 (U_succ @u0) (Tm_type @u0) @x1 (PulseCore.Heap.Ref_@a @lb5))
        (Prims.eq2 @u0 (FStar.PCM.pcm @u0 @x1) @x2 (PulseCore.Heap.Ref_@p @lb5)))
       (FStar.PCM.compatible @u0 @x1 @x2 @x3 (PulseCore.Heap.Ref_@v @lb5)))))
    :pattern ((PulseCore.Heap.pts_to_cell @u0 @x1 @x2 @x3 @x4))
    :qid equation_PulseCore.Heap.pts_to_cell))
  :named equation_PulseCore.Heap.pts_to_cell))
; Equation for PulseCore.Heap.ref
;;; Fact-ids: Name PulseCore.Heap.ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(67,4-67,7); use=PulseCore.Heap.fsti(67,4-67,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (PulseCore.Heap.ref @u0 @x1 @x2) PulseCore.Heap.core_ref)
    :pattern ((PulseCore.Heap.ref @u0 @x1 @x2))
    :qid equation_PulseCore.Heap.ref))
  :named equation_PulseCore.Heap.ref))
; inversion axiom
;;; Fact-ids: Name PulseCore.Heap.core_ref; Namespace PulseCore.Heap; Name PulseCore.Heap.Null; Namespace PulseCore.Heap; Name PulseCore.Heap.Addr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(95,5-95,13); use=PulseCore.Heap.fst(95,5-95,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 PulseCore.Heap.core_ref)
     (or (is-PulseCore.Heap.Null @x1) (is-PulseCore.Heap.Addr @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 PulseCore.Heap.core_ref))
    :qid fuel_guarded_inversion_PulseCore.Heap.core_ref))
  :named fuel_guarded_inversion_PulseCore.Heap.core_ref))
; function token typing
;;; Fact-ids: Name PulseCore.Heap.pts_to; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(354,4-354,10); use=PulseCore.Heap.fst(354,4-354,10)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap.pts_to@tok @u0) (Tm_arrow_84f70be69b35cd994629105d22deef5f @u0))
    :pattern ((PulseCore.Heap.pts_to@tok @u0))
    :qid function_token_typing_PulseCore.Heap.pts_to))
  :named function_token_typing_PulseCore.Heap.pts_to))
; haseq for Tm_refine_d049d55d718dadff07fbf2bce3c2a11f
;;; Fact-ids: Name PulseCore.Heap.__proj__Addr__item___0; Namespace PulseCore.Heap
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_d049d55d718dadff07fbf2bce3c2a11f))
   (Valid (Prims.hasEq U_zero PulseCore.Heap.core_ref)))
  :named haseqTm_refine_d049d55d718dadff07fbf2bce3c2a11f))
; interpretation_Tm_abs_69263fafa71511c10b4a9a6440abc9d5
;;; Fact-ids: Name PulseCore.Heap.pts_to; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(356,4-358,50); use=PulseCore.Heap.fst(356,4-358,50)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_69263fafa71511c10b4a9a6440abc9d5 @u1 @x2 @x3 @x4 @x5) @x0)
     (Prims.l_and
      (Prims.l_and
       (Prims.b2t (PulseCore.Heap.uu___is_Addr @x2))
       (Prims.b2t (PulseCore.Heap.contains_addr @u1 @x0 (PulseCore.Heap.__proj__Addr__item___0 @x2))))
      (PulseCore.Heap.pts_to_cell
       @u1
       @x3
       @x4
       @x5
       (PulseCore.Heap.select_addr @u1 @x0 (PulseCore.Heap.__proj__Addr__item___0 @x2)))))
    :pattern ((ApplyTT (Tm_abs_69263fafa71511c10b4a9a6440abc9d5 @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_69263fafa71511c10b4a9a6440abc9d5))
  :named interpretation_Tm_abs_69263fafa71511c10b4a9a6440abc9d5))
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
;;; Fact-ids: Name PulseCore.Heap.core_ref; Namespace PulseCore.Heap; Name PulseCore.Heap.Null; Namespace PulseCore.Heap; Name PulseCore.Heap.Addr; Namespace PulseCore.Heap
(assert
 (! (HasType PulseCore.Heap.core_ref (Tm_type U_zero)) :named kinding_PulseCore.Heap.core_ref@tok))
; kinding_Tm_arrow_84f70be69b35cd994629105d22deef5f
;;; Fact-ids: Name PulseCore.Heap.pts_to; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(67,26-212,66); use=PulseCore.Heap.fsti(212,51-212,52)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_84f70be69b35cd994629105d22deef5f @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_84f70be69b35cd994629105d22deef5f @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_84f70be69b35cd994629105d22deef5f))
  :named kinding_Tm_arrow_84f70be69b35cd994629105d22deef5f))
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
;;; Fact-ids: Name PulseCore.Heap.__proj__Addr__item___0; Namespace PulseCore.Heap
(assert
 (! (forall ((@x0 Term))
   (! (= (PulseCore.Heap.__proj__Addr__item___0 @x0) (PulseCore.Heap.Addr_@_0 @x0))
    :pattern ((PulseCore.Heap.__proj__Addr__item___0 @x0))
    :qid proj_equation_PulseCore.Heap.Addr_@_0))
  :named proj_equation_PulseCore.Heap.Addr_@_0))
; Projection inverse
;;; Fact-ids: Name PulseCore.Heap.core_ref; Namespace PulseCore.Heap; Name PulseCore.Heap.Null; Namespace PulseCore.Heap; Name PulseCore.Heap.Addr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(97,4-97,8); use=PulseCore.Heap.fst(97,4-97,8)
  (forall ((@x0 Term))
   (! (= (PulseCore.Heap.Addr_@_0 (PulseCore.Heap.Addr @x0)) @x0)
    :pattern ((PulseCore.Heap.Addr @x0))
    :qid projection_inverse_PulseCore.Heap.Addr_@_0))
  :named projection_inverse_PulseCore.Heap.Addr_@_0))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap.__proj__Addr__item___0; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(97,4-97,8); use=PulseCore.Heap.fst(97,4-97,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_d049d55d718dadff07fbf2bce3c2a11f)
     (and
      (HasTypeFuel @u0 @x1 PulseCore.Heap.core_ref)
      ;; def=PulseCore.Heap.fst(97,4-97,8); use=PulseCore.Heap.fst(97,4-97,8)
      (BoxBool_proj_0 (PulseCore.Heap.uu___is_Addr @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_d049d55d718dadff07fbf2bce3c2a11f))
    :qid refinement_interpretation_Tm_refine_d049d55d718dadff07fbf2bce3c2a11f))
  :named refinement_interpretation_Tm_refine_d049d55d718dadff07fbf2bce3c2a11f))
; refinement kinding
;;; Fact-ids: Name PulseCore.Heap.__proj__Addr__item___0; Namespace PulseCore.Heap
(assert
 (! (HasType Tm_refine_d049d55d718dadff07fbf2bce3c2a11f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_d049d55d718dadff07fbf2bce3c2a11f))
; subterm ordering
;;; Fact-ids: Name PulseCore.Heap.core_ref; Namespace PulseCore.Heap; Name PulseCore.Heap.Null; Namespace PulseCore.Heap; Name PulseCore.Heap.Addr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(97,4-97,8); use=PulseCore.Heap.fst(97,4-97,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (PulseCore.Heap.Addr @x1) PulseCore.Heap.core_ref)
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (PulseCore.Heap.Addr @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (PulseCore.Heap.Addr @x1) PulseCore.Heap.core_ref))
    :qid subterm_ordering_PulseCore.Heap.Addr))
  :named subterm_ordering_PulseCore.Heap.Addr))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Heap.pts_to; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(354,4-354,10); use=PulseCore.Heap.fst(354,4-354,10)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Heap.fst(354,4-354,10); use=PulseCore.Heap.fst(354,4-354,10)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Heap.pts_to@tok @u0) @x1) @x2) @x3) @x4)
       (PulseCore.Heap.pts_to @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Heap.pts_to@tok @u0) @x1) @x2) @x3) @x4))
      :pattern ((PulseCore.Heap.pts_to @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_PulseCore.Heap.pts_to.1))
    :pattern ((PulseCore.Heap.pts_to@tok @u0))
    :qid token_correspondence_PulseCore.Heap.pts_to))
  :named token_correspondence_PulseCore.Heap.pts_to))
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
;;; Fact-ids: Name PulseCore.Heap.__proj__Addr__item___0; Namespace PulseCore.Heap
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Tm_refine_d049d55d718dadff07fbf2bce3c2a11f)
     (HasType (PulseCore.Heap.__proj__Addr__item___0 @x0) PulseCore.Heap.addr))
    :pattern ((PulseCore.Heap.__proj__Addr__item___0 @x0))
    :qid typing_PulseCore.Heap.__proj__Addr__item___0))
  :named typing_PulseCore.Heap.__proj__Addr__item___0))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.pts_to; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(354,4-354,10); use=PulseCore.Heap.fst(354,4-354,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 (PulseCore.Heap.ref @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType (PulseCore.Heap.pts_to @u0 @x1 @x2 @x3 @x4) (PulseCore.Heap.slprop @u0)))
    :pattern ((PulseCore.Heap.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.Heap.pts_to))
  :named typing_PulseCore.Heap.pts_to))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.pts_to_cell; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(342,4-342,15); use=PulseCore.Heap.fst(342,4-342,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 (PulseCore.Heap.cell @u0)))
     (HasType (PulseCore.Heap.pts_to_cell @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((PulseCore.Heap.pts_to_cell @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.Heap.pts_to_cell))
  :named typing_PulseCore.Heap.pts_to_cell))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.ref; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(67,4-67,7); use=PulseCore.Heap.fsti(67,4-67,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType (PulseCore.Heap.ref @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((PulseCore.Heap.ref @u0 @x1 @x2))
    :qid typing_PulseCore.Heap.ref))
  :named typing_PulseCore.Heap.ref))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.uu___is_Addr; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(97,4-97,8); use=PulseCore.Heap.fst(97,4-97,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.Heap.core_ref)
     (HasType (PulseCore.Heap.uu___is_Addr @x0) Prims.bool))
    :pattern ((PulseCore.Heap.uu___is_Addr @x0))
    :qid typing_PulseCore.Heap.uu___is_Addr))
  :named typing_PulseCore.Heap.uu___is_Addr))
; typing_Tm_abs_69263fafa71511c10b4a9a6440abc9d5
;;; Fact-ids: Name PulseCore.Heap.pts_to; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(356,4-358,50); use=PulseCore.Heap.fst(356,4-358,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_69263fafa71511c10b4a9a6440abc9d5 @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_89c3c0ec52f454f058805668bfef6aed @u0))
    :pattern ((Tm_abs_69263fafa71511c10b4a9a6440abc9d5 @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_69263fafa71511c10b4a9a6440abc9d5))
  :named typing_Tm_abs_69263fafa71511c10b4a9a6440abc9d5))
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
; typing for data constructor proxy
;;; Fact-ids: Name PulseCore.Heap.core_ref; Namespace PulseCore.Heap; Name PulseCore.Heap.Null; Namespace PulseCore.Heap; Name PulseCore.Heap.Addr; Namespace PulseCore.Heap
(assert
 (! (HasType PulseCore.Heap.Null@tok PulseCore.Heap.core_ref)
  :named typing_tok_PulseCore.Heap.Null@tok))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (pcm: FStar.PCM.pcm a)
;   (r: PulseCore.Heap.ref a pcm)
;   (x: a)
;   (y: a)
;   (h: PulseCore.Heap.heap).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     PulseCore.Heap.interp (PulseCore.Heap.pts_to r x) h /\ FStar.PCM.compatible pcm y x /\
;     (forall (pure_result: Prims.unit).
;         PulseCore.Heap.interp (PulseCore.Heap.pts_to r y) h ==> p pure_result) ==>
;     Addr? r /\
;     (forall (any_result: PulseCore.Heap.ref a pcm).
;         r == any_result ==>
;         (forall (any_result: PulseCore.Heap.addr).
;             r._0 == any_result ==>
;             PulseCore.Heap.contains_addr h r._0 /\
;             (forall (return_val: a: PulseCore.Heap.addr{PulseCore.Heap.contains_addr h a}).
;                 return_val == r._0 ==>
;                 r._0 == return_val ==>
;                 (forall (any_result: PulseCore.Heap.cell).
;                     PulseCore.Heap.select_addr h r._0 == any_result ==>
;                     (forall (b: Type) (b: FStar.PCM.pcm b) (b: b).
;                         any_result == PulseCore.Heap.Ref b b b ==>
;                         Prims.has_type b a /\
;                         (forall (any_result: b).
;                             b == any_result ==>
;                             FStar.PCM.compatible pcm y x /\ FStar.PCM.compatible pcm x b /\
;                             (forall (pure_result: Prims.unit).
;                                 FStar.PCM.compatible pcm y b ==> p pure_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pts_to_evolve’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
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
       (HasType @x1 (FStar.PCM.pcm a @x0))
       (HasType @x2 (PulseCore.Heap.ref a @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (PulseCore.Heap.heap a)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=PulseCore.Heap.fst(1243,21-1243,42); use=PulseCore.Heap.fst(1245,3-1246,31)
          (Valid
           ;; def=PulseCore.Heap.fst(1243,21-1243,42); use=PulseCore.Heap.fst(1245,3-1246,31)
           (PulseCore.Heap.interp a (PulseCore.Heap.pts_to a @x0 @x1 @x2 @x3) @x5))
          ;; def=PulseCore.Heap.fst(1243,46-1243,64); use=PulseCore.Heap.fst(1245,3-1246,31)
          (Valid
           ;; def=PulseCore.Heap.fst(1243,46-1243,64); use=PulseCore.Heap.fst(1245,3-1246,31)
           (FStar.PCM.compatible a @x0 @x1 @x4 @x3))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap.fst(1245,3-1246,31)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=PulseCore.Heap.fst(1244,20-1244,43); use=PulseCore.Heap.fst(1245,3-1246,31)
              (or
               label_2
               ;; def=PulseCore.Heap.fst(1244,20-1244,43); use=PulseCore.Heap.fst(1245,3-1246,31)
               (Valid
                ;; def=PulseCore.Heap.fst(1244,20-1244,43); use=PulseCore.Heap.fst(1245,3-1246,31)
                (PulseCore.Heap.interp a (PulseCore.Heap.pts_to a @x0 @x1 @x2 @x4) @x5))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1245,3-1246,31)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1245,3-1246,31)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1245,3-1246,31)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1245,3-1246,31)
               (ApplyTT @x6 @x7)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap.fst(1245,3-1246,31)
         (and
          ;; def=PulseCore.Heap.fst(97,4-97,8); use=PulseCore.Heap.fst(1245,50-1245,51)
          (or
           label_3
           ;; def=PulseCore.Heap.fst(97,4-97,8); use=PulseCore.Heap.fst(1245,50-1245,51)
           (BoxBool_proj_0 (PulseCore.Heap.uu___is_Addr @x2)))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap.fst(1245,3-1246,31)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 (PulseCore.Heap.ref a @x0 @x1))
              ;; def=PulseCore.Heap.fst(97,4-1242,43); use=PulseCore.Heap.fst(1245,3-1246,31)
              (= @x2 @x7))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap.fst(1245,3-1246,31)
             (forall ((@x8 Term))
              (! (implies
                (and
                 (HasType @x8 PulseCore.Heap.addr)
                 ;; def=PulseCore.Heap.fst(52,25-1245,52); use=PulseCore.Heap.fst(1245,26-1245,52)
                 (= (PulseCore.Heap.__proj__Addr__item___0 @x2) @x8))
                ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap.fst(1245,3-1246,31)
                (and
                 ;; def=PulseCore.Heap.fst(52,33-52,50); use=PulseCore.Heap.fst(1245,40-1245,52)
                 (or
                  label_4
                  ;; def=PulseCore.Heap.fst(52,33-52,50); use=PulseCore.Heap.fst(1245,40-1245,52)
                  (BoxBool_proj_0
                   (PulseCore.Heap.contains_addr a @x5 (PulseCore.Heap.__proj__Addr__item___0 @x2))))
                 ;; def=Prims.fst(322,2-322,58); use=PulseCore.Heap.fst(1245,3-1246,31)
                 (forall ((@x9 Term))
                  (! (implies
                    (and
                     (HasType @x9 (Tm_refine_4cd10bd9030a21782d7ce798a4b9456e a @x5))
                     ;; def=Prims.fst(322,26-322,41); use=PulseCore.Heap.fst(1245,3-1246,31)
                     (= @x9 (PulseCore.Heap.__proj__Addr__item___0 @x2))
                     ;; def=PulseCore.Heap.fst(52,26-1245,52); use=PulseCore.Heap.fst(1245,3-1246,31)
                     (= (PulseCore.Heap.__proj__Addr__item___0 @x2) @x9))
                    ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap.fst(1245,3-1246,31)
                    (forall ((@x10 Term))
                     (! (implies
                       (and
                        (HasType @x10 (PulseCore.Heap.cell a))
                        ;; def=PulseCore.Heap.fst(1245,8-1245,53); use=PulseCore.Heap.fst(1245,8-1245,53)
                        (=
                         (PulseCore.Heap.select_addr
                          a
                          @x5
                          (PulseCore.Heap.__proj__Addr__item___0 @x2))
                         @x10))
                       ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap.fst(1245,3-1246,31)
                       (forall ((@x11 Term))
                        (! (implies
                          (HasType @x11 (Tm_type a))
                          ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap.fst(1245,3-1246,31)
                          (forall ((@x12 Term))
                           (! (implies
                             (HasType @x12 (FStar.PCM.pcm a @x11))
                             ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap.fst(1245,3-1246,31)
                             (forall ((@x13 Term))
                              (! (implies
                                (and
                                 (HasType @x13 @x11)
                                 ;; def=PulseCore.Heap.fst(1245,8-1245,22); use=PulseCore.Heap.fst(1245,8-1245,22)
                                 (= @x10 (PulseCore.Heap.Ref a @x11 @x12 @x13)))
                                ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap.fst(1245,3-1246,31)
                                (and
                                 ;; def=PulseCore.Heap.fst(1245,20-1245,22); use=PulseCore.Heap.fst(1246,29-1246,31)
                                 (or label_5 (HasType @x13 @x0))
                                 ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap.fst(1245,3-1246,31)
                                 (forall ((@x14 Term))
                                  (! (implies
                                    (and
                                     (HasType @x14 @x11)
                                     ;; def=FStar.PCM.fst(107,34-107,35); use=PulseCore.Heap.fst(1245,3-1246,31)
                                     (= @x13 @x14))
                                    ;; def=Prims.fst(409,29-409,97); use=PulseCore.Heap.fst(1246,4-1246,20)
                                    (and
                                     ;; def=FStar.PCM.fst(108,21-108,39); use=PulseCore.Heap.fst(1246,4-1246,20)
                                     (or
                                      label_6
                                      ;; def=FStar.PCM.fst(108,21-108,39); use=PulseCore.Heap.fst(1246,4-1246,20)
                                      (Valid
                                       ;; def=FStar.PCM.fst(108,21-108,39); use=PulseCore.Heap.fst(1246,4-1246,20)
                                       (FStar.PCM.compatible a @x0 @x1 @x4 @x3)))
                                     ;; def=FStar.PCM.fst(108,43-108,61); use=PulseCore.Heap.fst(1246,4-1246,20)
                                     (or
                                      label_7
                                      ;; def=FStar.PCM.fst(108,43-108,61); use=PulseCore.Heap.fst(1246,4-1246,20)
                                      (Valid
                                       ;; def=FStar.PCM.fst(108,43-108,61); use=PulseCore.Heap.fst(1246,4-1246,20)
                                       (FStar.PCM.compatible a @x0 @x1 @x3 @x13)))
                                     ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap.fst(1246,4-1246,20)
                                     (forall ((@x15 Term))
                                      (! (implies
                                        (and
                                         (HasType @x15 Prims.unit)
                                         ;; def=FStar.PCM.fst(109,19-109,39); use=PulseCore.Heap.fst(1246,4-1246,20)
                                         (Valid
                                          ;; def=FStar.PCM.fst(109,19-109,39); use=PulseCore.Heap.fst(1246,4-1246,20)
                                          (FStar.PCM.compatible a @x0 @x1 @x4 @x13)))
                                        ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1246,4-1246,20)
                                        (Valid
                                         ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1246,4-1246,20)
                                         (ApplyTT @x6 @x15)))
                                       :qid @query.11))))
                                   :qid @query.10))))
                               :qid @query.9)))
                            :qid @query.8)))
                         :qid @query.7)))
                      :qid @query.6)))
                   :qid @query.5))))
               :qid @query.4)))
            :qid @query.3))))
        :qid @query.1)))
     :qid @query)))
  :named @query))
(set-option :rlimit 10000000)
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

; QUERY ID: (PulseCore.Heap.pts_to_evolve, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___52 () Universe)
; universe local constant
(declare-fun uu___53 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; x: erased a -> Prims.GTot Type
(declare-fun Tm_arrow_1886d2546956fa31a74bba86a2a015ba (Universe Term Universe) Term)
; kinding_Tm_arrow_1886d2546956fa31a74bba86a2a015ba
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fst(1256,33-1256,43); use=PulseCore.Heap.fst(1257,12-1261,15)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_1886d2546956fa31a74bba86a2a015ba @u0 @x1 @u2)
     (Tm_type (U_max (U_succ (U_succ @u2)) @u0)))
    :pattern
     ((HasType
       (Tm_arrow_1886d2546956fa31a74bba86a2a015ba @u0 @x1 @u2)
       (Tm_type (U_max (U_succ (U_succ @u2)) @u0))))
    :qid kinding_Tm_arrow_1886d2546956fa31a74bba86a2a015ba))
  :named kinding_Tm_arrow_1886d2546956fa31a74bba86a2a015ba))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fst(1256,33-1256,43); use=PulseCore.Heap.fst(1257,12-1261,15)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_1886d2546956fa31a74bba86a2a015ba @u2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_1886d2546956fa31a74bba86a2a015ba @u2 @x3 @u4)))
    :qid PulseCore.Heap_pre_typing_Tm_arrow_1886d2546956fa31a74bba86a2a015ba))
  :named PulseCore.Heap_pre_typing_Tm_arrow_1886d2546956fa31a74bba86a2a015ba))
; interpretation_Tm_arrow_1886d2546956fa31a74bba86a2a015ba
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fst(1256,33-1256,43); use=PulseCore.Heap.fst(1257,12-1261,15)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1886d2546956fa31a74bba86a2a015ba @u1 @x2 @u3))
     (and
      ;; def=PulseCore.Heap.fst(1256,33-1256,43); use=PulseCore.Heap.fst(1257,12-1261,15)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (FStar.Ghost.erased @u1 @x2))
         (HasType (ApplyTT @x0 @x4) (Tm_type (U_succ @u3))))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.Heap_interpretation_Tm_arrow_1886d2546956fa31a74bba86a2a015ba.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1886d2546956fa31a74bba86a2a015ba @u1 @x2 @u3)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_1886d2546956fa31a74bba86a2a015ba))
  :named PulseCore.Heap_interpretation_Tm_arrow_1886d2546956fa31a74bba86a2a015ba))
(declare-fun Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0 (Universe Term Universe Term) Term)
; typing_Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fst(785,8-785,26); use=PulseCore.Heap.fst(1257,12-1261,15)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (HasType
     (Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0 @u0 @x1 @u2 @x3)
     (Tm_arrow_1886d2546956fa31a74bba86a2a015ba @u0 @x1 @u2))
    :pattern ((Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0 @u0 @x1 @u2 @x3))
    :qid typing_Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0))
  :named typing_Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0))
; interpretation_Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Heap.fst(785,8-785,26); use=PulseCore.Heap.fst(1257,12-1261,15)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0 @u1 @x2 @u3 @x4) @x0)
     (PulseCore.Heap.full_hheap @u3 (ApplyTT @x4 (FStar.Ghost.reveal @u1 @x2 @x0))))
    :pattern ((ApplyTT (Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0 @u1 @x2 @u3 @x4) @x0))
    :qid interpretation_Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0))
  :named interpretation_Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0))












; Encoding query formula : forall (immut: Prims.bool)
;   (fp: PulseCore.Heap.slprop)
;   (a: Type)
;   (fp': (_: a -> PulseCore.Heap.slprop))
;   (act: PulseCore.Heap.action fp a fp').
;   (* - Could not prove post-condition *)
;   forall (h: PulseCore.Heap.full_hheap fp).
;     (* - Could not prove post-condition *)
;     forall (p: Prims.pure_post (x: FStar.Ghost.erased a & PulseCore.Heap.full_hheap (fp' x))).
;       (forall (pure_result: x: FStar.Ghost.erased a & PulseCore.Heap.full_hheap (fp' x)).
;           (let (| x , m1 |) = pure_result in
;             forall (frame: PulseCore.Heap.slprop).
;               PulseCore.Heap.frame_related_heaps h m1 fp (fp' x) frame immut) ==>
;           p pure_result) ==>
;       (forall (b: x: a & PulseCore.Heap.full_hheap (fp' x)).
;           act h == b ==>
;           (forall (b: a) (b: PulseCore.Heap.full_hheap (fp' b)).
;               b == (| b, b |) ==>
;               (forall (b: FStar.Ghost.erased a).
;                   b == b ==>
;                   (PulseCore.Heap.interp (fp' b) b ==> PulseCore.Heap.interp (fp' b) b) /\
;                   (forall (any_result: PulseCore.Heap.full_hheap (fp' b)).
;                       b == any_result ==>
;                       (forall (any_result:
;                           x: FStar.Ghost.erased a & PulseCore.Heap.full_hheap (fp' x)).
;                           any_result ==
;                           (let (| x , h1 |) = act h in
;                             (| x, h1 |)) ==>
;                           (forall (return_val:
;                               x: FStar.Ghost.erased a & PulseCore.Heap.full_hheap (fp' x)).
;                               return_val == any_result ==> p return_val))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let erase_action_result’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 Prims.bool)
       (HasType @x1 (PulseCore.Heap.slprop uu___52))
       (HasType @x2 (Tm_type uu___53))
       (HasType @x3 (Tm_arrow_ada200d99071a6efc8d933c91b58b623 @x2 uu___52 uu___53))
       (HasType @x4 (PulseCore.Heap.action uu___52 uu___53 @x0 @x1 @x2 @x3)))
      ;; def=PulseCore.Heap.fst(1255,1-1263,32); use=PulseCore.Heap.fst(1255,1-1263,32)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (PulseCore.Heap.full_hheap uu___52 @x1))
         ;; def=Prims.fst(373,4-373,44); use=PulseCore.Heap.fst(1255,1-1263,32)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType
              @x6
              (Prims.pure_post
               (U_max (U_succ uu___52) uu___53)
               (Prims.dtuple2
                uu___53
                (U_succ uu___52)
                (FStar.Ghost.erased uu___53 @x2)
                (Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0 uu___53 @x2 uu___52 @x3))))
             ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap.fst(1257,12-1261,15)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (or
                  label_1
                  (HasType
                   @x7
                   (Prims.dtuple2
                    uu___53
                    (U_succ uu___52)
                    (FStar.Ghost.erased uu___53 @x2)
                    (Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0 uu___53 @x2 uu___52 @x3))))
                 (let ((@lb8 @x7))
                  ;; def=PulseCore.Heap.fst(788,9-788,74); use=PulseCore.Heap.fst(1257,12-1261,15)
                  (forall ((@x9 Term))
                   (! (implies
                     (HasType @x9 (PulseCore.Heap.slprop uu___52))
                     ;; def=PulseCore.Heap.fst(788,24-788,73); use=PulseCore.Heap.fst(1257,12-1261,15)
                     (or
                      label_2
                      ;; def=PulseCore.Heap.fst(788,24-788,73); use=PulseCore.Heap.fst(1257,12-1261,15)
                      (Valid
                       ;; def=PulseCore.Heap.fst(788,24-788,73); use=PulseCore.Heap.fst(1257,12-1261,15)
                       (PulseCore.Heap.frame_related_heaps
                        uu___52
                        @x5
                        (Prims.Mkdtuple2_@_2 @lb8)
                        @x1
                        (ApplyTT @x3 (FStar.Ghost.reveal uu___53 @x2 (Prims.Mkdtuple2_@_1 @lb8)))
                        @x9
                        @x0))))
                    :qid @query.4))))
                ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1257,12-1261,15)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1257,12-1261,15)
                 (ApplyTT @x6 @x7)))
               :pattern
                (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1257,12-1261,15)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1257,12-1261,15)
                  (ApplyTT @x6 @x7)))
               :qid @query.3)))
            ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap.fst(1257,12-1261,15)
            (forall ((@x7 Term))
             (! (implies
               (and
                (HasType
                 @x7
                 (Prims.dtuple2
                  uu___53
                  (U_succ uu___52)
                  @x2
                  (Tm_abs_d953a3405f1683da0c7c32990e0291d8 @x2 uu___52 uu___53 @x3)))
                ;; def=PulseCore.Heap.fst(1258,8-1258,27); use=PulseCore.Heap.fst(1258,8-1258,27)
                (= (ApplyTT @x4 @x5) @x7))
               ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap.fst(1257,12-1261,15)
               (forall ((@x8 Term))
                (! (implies
                  (HasType @x8 @x2)
                  ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap.fst(1257,12-1261,15)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType @x9 (PulseCore.Heap.full_hheap uu___52 (ApplyTT @x3 @x8)))
                      ;; def=PulseCore.Heap.fst(1258,8-1258,19); use=PulseCore.Heap.fst(1258,8-1258,19)
                      (=
                       @x7
                       (Prims.Mkdtuple2
                        uu___53
                        (U_succ uu___52)
                        @x2
                        (Tm_abs_d953a3405f1683da0c7c32990e0291d8 @x2 uu___52 uu___53 @x3)
                        @x8
                        @x9)))
                     ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap.fst(1257,12-1261,15)
                     (forall ((@x10 Term))
                      (! (implies
                        (and
                         (HasType @x10 (FStar.Ghost.erased uu___53 @x2))
                         ;; def=PulseCore.Heap.fst(1259,8-1259,29); use=PulseCore.Heap.fst(1259,8-1259,29)
                         (= (FStar.Ghost.hide uu___53 @x2 @x8) @x10))
                        ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap.fst(1257,12-1261,15)
                        (and
                         (implies
                          ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1260,43-1260,45)
                          (Valid
                           ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1260,43-1260,45)
                           (PulseCore.Heap.interp uu___52 (ApplyTT @x3 @x8) @x9))
                          ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1260,43-1260,45)
                          (or
                           label_3
                           ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1260,43-1260,45)
                           (Valid
                            ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1260,43-1260,45)
                            (PulseCore.Heap.interp
                             uu___52
                             (ApplyTT @x3 (FStar.Ghost.reveal uu___53 @x2 @x10))
                             @x9))))
                         ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap.fst(1257,12-1261,15)
                         (forall ((@x11 Term))
                          (! (implies
                            (and
                             (HasType @x11 (PulseCore.Heap.full_hheap uu___52 (ApplyTT @x3 @x8)))
                             ;; def=PulseCore.Heap.fst(1258,14-1260,10); use=PulseCore.Heap.fst(1260,8-1260,45)
                             (= @x9 @x11))
                            ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap.fst(1257,12-1261,15)
                            (forall ((@x12 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x12
                                 (Prims.dtuple2
                                  uu___53
                                  (U_succ uu___52)
                                  (FStar.Ghost.erased uu___53 @x2)
                                  (Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0 uu___53 @x2 uu___52 @x3)))
                                ;; def=PulseCore.Heap.fst(784,7-1261,15); use=PulseCore.Heap.fst(1257,12-1261,15)
                                (=
                                 @x12
                                 (let ((@lb13 (ApplyTT @x4 @x5)))
                                  (Prims.Mkdtuple2
                                   uu___53
                                   (U_succ uu___52)
                                   (FStar.Ghost.erased uu___53 @x2)
                                   (Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0 uu___53 @x2 uu___52 @x3)
                                   (FStar.Ghost.hide uu___53 @x2 (Prims.Mkdtuple2_@_1 @lb13))
                                   (Prims.Mkdtuple2_@_2 @lb13)))))
                               ;; def=Prims.fst(322,2-322,58); use=PulseCore.Heap.fst(1255,1-1263,32)
                               (forall ((@x13 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x13
                                    (Prims.dtuple2
                                     uu___53
                                     (U_succ uu___52)
                                     (FStar.Ghost.erased uu___53 @x2)
                                     (Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0
                                      uu___53
                                      @x2
                                      uu___52
                                      @x3)))
                                   ;; def=Prims.fst(322,26-322,41); use=PulseCore.Heap.fst(1255,1-1263,32)
                                   (= @x13 @x12))
                                  ;; def=Prims.fst(322,46-322,58); use=PulseCore.Heap.fst(1255,1-1263,32)
                                  (Valid
                                   ;; def=Prims.fst(322,46-322,58); use=PulseCore.Heap.fst(1255,1-1263,32)
                                   (ApplyTT @x6 @x13)))
                                 :qid @query.11)))
                              :qid @query.10)))
                           :qid @query.9))))
                       :qid @query.8)))
                    :qid @query.7)))
                 :qid @query.6)))
              :qid @query.5)))
           :qid @query.2)))
        :qid @query.1)))
     :qid @query)))
  :named @query))
(set-option :rlimit 10000000)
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

; QUERY ID: (PulseCore.Heap.erase_action_result, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.Heap.erase_action_result (Universe Universe Term Term Term Term Term) Term)
(declare-fun PulseCore.Heap.erase_action_result@tok (Universe Universe) Term)
(declare-fun PulseCore.Heap.refined_pre_action (Universe Universe Term Term Term Term) Term)
(declare-fun
 PulseCore.Heap.refined_pre_action_as_action
 (Universe Universe Term Term Term Term Term)
 Term)
(declare-fun Tm_abs_607a02ab2edd395afc830d16a31e7736 (Universe Term Universe Term) Term)
(declare-fun Tm_abs_866d782af79f3695a8fa3c5060b298d1 (Universe Term Universe Term Term Term) Term)
(declare-fun Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0 (Universe Term Universe Term) Term)
(declare-fun Tm_abs_c4b312a4e2238f641c23f2519d13a266 (Universe Term Universe Term Term Term) Term)
; m0: full_hheap fp0 -> Pure (x: a & full_hheap (fp1 x))
(declare-fun Tm_arrow_0c3afbf381508f6afe5fc91e6129c4b6 (Universe Term Universe Term Term Term) Term)
; x: erased a -> Prims.GTot Type
(declare-fun Tm_arrow_1886d2546956fa31a74bba86a2a015ba (Universe Term Universe) Term)
; x: erased a -> slprop
(declare-fun Tm_arrow_80bfb86ca0c982ead7c9785248077a56 (Universe Term Universe) Term)
; act: action fp a fp' -> action fp (erased a) (fun x -> fp' x)
(declare-fun Tm_arrow_c34f72f3b6642a6e23d216c5021c0015 (Universe Universe) Term)
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
(declare-fun
 Tm_refine_c1c41109de97ce322bb58bfdc0621201
 (Universe Universe Term Term Term Term Term)
 Term)
; interpretation_Tm_arrow_0c3afbf381508f6afe5fc91e6129c4b6
;;; Fact-ids: Name PulseCore.Heap.refined_pre_action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(783,5-785,27); use=PulseCore.Heap.fst(783,5-785,27)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0c3afbf381508f6afe5fc91e6129c4b6 @u1 @x2 @u3 @x4 @x5 @x6))
     (and
      ;; def=PulseCore.Heap.fst(783,5-785,27); use=PulseCore.Heap.fst(783,5-785,27)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 (PulseCore.Heap.full_hheap @u1 @x2))
         (HasType
          (ApplyTT @x0 @x7)
          (Tm_refine_c1c41109de97ce322bb58bfdc0621201 @u3 @u1 @x7 @x2 @x4 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x7))
        :qid PulseCore.Heap_interpretation_Tm_arrow_0c3afbf381508f6afe5fc91e6129c4b6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0c3afbf381508f6afe5fc91e6129c4b6 @u1 @x2 @u3 @x4 @x5 @x6)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_0c3afbf381508f6afe5fc91e6129c4b6))
  :named PulseCore.Heap_interpretation_Tm_arrow_0c3afbf381508f6afe5fc91e6129c4b6))
; interpretation_Tm_arrow_1886d2546956fa31a74bba86a2a015ba
;;; Fact-ids: Name PulseCore.Heap.erase_action_result; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(1256,33-1256,43); use=PulseCore.Heap.fst(1256,33-1261,15)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1886d2546956fa31a74bba86a2a015ba @u1 @x2 @u3))
     (and
      ;; def=PulseCore.Heap.fst(1256,33-1256,43); use=PulseCore.Heap.fst(1256,33-1261,15)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (FStar.Ghost.erased @u1 @x2))
         (HasType (ApplyTT @x0 @x4) (Tm_type (U_succ @u3))))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.Heap_interpretation_Tm_arrow_1886d2546956fa31a74bba86a2a015ba.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1886d2546956fa31a74bba86a2a015ba @u1 @x2 @u3)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_1886d2546956fa31a74bba86a2a015ba))
  :named PulseCore.Heap_interpretation_Tm_arrow_1886d2546956fa31a74bba86a2a015ba))
; interpretation_Tm_arrow_80bfb86ca0c982ead7c9785248077a56
;;; Fact-ids: Name PulseCore.Heap.erase_action_result; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(435,50-640,29); use=PulseCore.Heap.fst(1248,4-1248,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_80bfb86ca0c982ead7c9785248077a56 @u1 @x2 @u3))
     (and
      ;; def=PulseCore.Heap.fsti(435,50-640,29); use=PulseCore.Heap.fst(1248,4-1248,23)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (FStar.Ghost.erased @u1 @x2))
         (HasType (ApplyTT @x0 @x4) (PulseCore.Heap.slprop @u3)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.Heap_interpretation_Tm_arrow_80bfb86ca0c982ead7c9785248077a56.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_80bfb86ca0c982ead7c9785248077a56 @u1 @x2 @u3)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_80bfb86ca0c982ead7c9785248077a56))
  :named PulseCore.Heap_interpretation_Tm_arrow_80bfb86ca0c982ead7c9785248077a56))
; interpretation_Tm_arrow_c34f72f3b6642a6e23d216c5021c0015
;;; Fact-ids: Name PulseCore.Heap.erase_action_result; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(434,41-640,46); use=PulseCore.Heap.fst(1248,4-1248,23)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c34f72f3b6642a6e23d216c5021c0015 @u1 @u2))
     (and
      ;; def=PulseCore.Heap.fsti(434,41-640,46); use=PulseCore.Heap.fst(1248,4-1248,23)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x3 Prims.bool)
          (HasType @x4 (PulseCore.Heap.slprop @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_arrow_ada200d99071a6efc8d933c91b58b623 @x5 @u1 @u2))
          (HasType @x7 (PulseCore.Heap.action @u1 @u2 @x3 @x4 @x5 @x6)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7)
          (PulseCore.Heap.action
           @u1
           @u2
           @x3
           @x4
           (FStar.Ghost.erased @u2 @x5)
           (Tm_abs_607a02ab2edd395afc830d16a31e7736 @u2 @x5 @u1 @x6))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7))
        :qid PulseCore.Heap_interpretation_Tm_arrow_c34f72f3b6642a6e23d216c5021c0015.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Heap.fsti(434,41-640,46); use=PulseCore.Heap.fst(1248,4-1248,23)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 Prims.bool) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.Heap_interpretation_Tm_arrow_c34f72f3b6642a6e23d216c5021c0015.2))
      ;; def=PulseCore.Heap.fsti(434,41-640,46); use=PulseCore.Heap.fst(1248,4-1248,23)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 Prims.bool) (HasType @x4 (PulseCore.Heap.slprop @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid PulseCore.Heap_interpretation_Tm_arrow_c34f72f3b6642a6e23d216c5021c0015.3))
      ;; def=PulseCore.Heap.fsti(434,41-640,46); use=PulseCore.Heap.fst(1248,4-1248,23)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 Prims.bool)
          (HasType @x4 (PulseCore.Heap.slprop @u1))
          (HasType @x5 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid PulseCore.Heap_interpretation_Tm_arrow_c34f72f3b6642a6e23d216c5021c0015.4))
      ;; def=PulseCore.Heap.fsti(434,41-640,46); use=PulseCore.Heap.fst(1248,4-1248,23)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 Prims.bool)
          (HasType @x4 (PulseCore.Heap.slprop @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_arrow_ada200d99071a6efc8d933c91b58b623 @x5 @u1 @u2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid PulseCore.Heap_interpretation_Tm_arrow_c34f72f3b6642a6e23d216c5021c0015.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c34f72f3b6642a6e23d216c5021c0015 @u1 @u2)))
    :qid PulseCore.Heap_interpretation_Tm_arrow_c34f72f3b6642a6e23d216c5021c0015))
  :named PulseCore.Heap_interpretation_Tm_arrow_c34f72f3b6642a6e23d216c5021c0015))
; Equation for PulseCore.Heap.erase_action_result
;;; Fact-ids: Name PulseCore.Heap.erase_action_result; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(1248,4-1248,23); use=PulseCore.Heap.fst(1248,4-1248,23)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (PulseCore.Heap.erase_action_result @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (PulseCore.Heap.refined_pre_action_as_action
      @u0
      @u1
      @x2
      @x3
      (FStar.Ghost.erased @u1 @x4)
      (Tm_abs_607a02ab2edd395afc830d16a31e7736 @u1 @x4 @u0 @x5)
      (Tm_abs_866d782af79f3695a8fa3c5060b298d1 @u0 @x3 @u1 @x4 @x5 @x6)))
    :pattern ((PulseCore.Heap.erase_action_result @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_PulseCore.Heap.erase_action_result))
  :named equation_PulseCore.Heap.erase_action_result))
; Equation for PulseCore.Heap.refined_pre_action
;;; Fact-ids: Name PulseCore.Heap.refined_pre_action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(781,4-781,22); use=PulseCore.Heap.fst(781,4-781,22)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (PulseCore.Heap.refined_pre_action @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_0c3afbf381508f6afe5fc91e6129c4b6 @u0 @x3 @u1 @x5 @x2 @x4))
    :pattern ((PulseCore.Heap.refined_pre_action @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_PulseCore.Heap.refined_pre_action))
  :named equation_PulseCore.Heap.refined_pre_action))
; Equation for PulseCore.Heap.refined_pre_action_as_action
;;; Fact-ids: Name PulseCore.Heap.refined_pre_action_as_action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(790,4-790,32); use=PulseCore.Heap.fst(790,4-790,32)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (PulseCore.Heap.refined_pre_action_as_action @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_abs_c4b312a4e2238f641c23f2519d13a266 @u0 @x3 @u1 @x4 @x5 @x6))
    :pattern ((PulseCore.Heap.refined_pre_action_as_action @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_PulseCore.Heap.refined_pre_action_as_action))
  :named equation_PulseCore.Heap.refined_pre_action_as_action))
; function token typing
;;; Fact-ids: Name PulseCore.Heap.erase_action_result; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(1248,4-1248,23); use=PulseCore.Heap.fst(1248,4-1248,23)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (PulseCore.Heap.erase_action_result@tok @u0 @u1)
     (Tm_arrow_c34f72f3b6642a6e23d216c5021c0015 @u0 @u1))
    :pattern ((PulseCore.Heap.erase_action_result@tok @u0 @u1))
    :qid function_token_typing_PulseCore.Heap.erase_action_result))
  :named function_token_typing_PulseCore.Heap.erase_action_result))
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; haseq for Tm_refine_c1c41109de97ce322bb58bfdc0621201
;;; Fact-ids: Name PulseCore.Heap.refined_pre_action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(784,7-785,27); use=PulseCore.Heap.fst(784,7-785,27)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max @u0 (U_succ @u1))
       (Tm_refine_c1c41109de97ce322bb58bfdc0621201 @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid
      (Prims.hasEq
       (U_max @u0 (U_succ @u1))
       (Prims.dtuple2 @u0 (U_succ @u1) @x6 (Tm_abs_d953a3405f1683da0c7c32990e0291d8 @x6 @u1 @u0 @x4)))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max @u0 (U_succ @u1))
        (Tm_refine_c1c41109de97ce322bb58bfdc0621201 @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_c1c41109de97ce322bb58bfdc0621201))
  :named haseqTm_refine_c1c41109de97ce322bb58bfdc0621201))
; interpretation_Tm_abs_607a02ab2edd395afc830d16a31e7736
;;; Fact-ids: Name PulseCore.Heap.erase_action_result; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(640,40-640,45); use=PulseCore.Heap.fst(1248,4-1248,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_607a02ab2edd395afc830d16a31e7736 @u1 @x2 @u3 @x4) @x0)
     (ApplyTT @x4 (FStar.Ghost.reveal @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_607a02ab2edd395afc830d16a31e7736 @u1 @x2 @u3 @x4) @x0))
    :qid interpretation_Tm_abs_607a02ab2edd395afc830d16a31e7736))
  :named interpretation_Tm_abs_607a02ab2edd395afc830d16a31e7736))
; interpretation_Tm_abs_866d782af79f3695a8fa3c5060b298d1
;;; Fact-ids: Name PulseCore.Heap.erase_action_result; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(1257,12-1261,15); use=PulseCore.Heap.fst(1257,12-1261,15)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_866d782af79f3695a8fa3c5060b298d1 @u1 @x2 @u3 @x4 @x5 @x6) @x0)
     (let ((@lb7 (ApplyTT @x6 @x0)))
      (Prims.Mkdtuple2
       @u3
       (U_succ @u1)
       (FStar.Ghost.erased @u3 @x4)
       (Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0 @u3 @x4 @u1 @x5)
       (FStar.Ghost.hide @u3 @x4 (Prims.Mkdtuple2_@_1 @lb7))
       (Prims.Mkdtuple2_@_2 @lb7))))
    :pattern ((ApplyTT (Tm_abs_866d782af79f3695a8fa3c5060b298d1 @u1 @x2 @u3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_866d782af79f3695a8fa3c5060b298d1))
  :named interpretation_Tm_abs_866d782af79f3695a8fa3c5060b298d1))
; interpretation_Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0
;;; Fact-ids: Name PulseCore.Heap.erase_action_result; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(785,8-785,26); use=PulseCore.Heap.fst(785,8-785,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0 @u1 @x2 @u3 @x4) @x0)
     (PulseCore.Heap.full_hheap @u3 (ApplyTT @x4 (FStar.Ghost.reveal @u1 @x2 @x0))))
    :pattern ((ApplyTT (Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0 @u1 @x2 @u3 @x4) @x0))
    :qid interpretation_Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0))
  :named interpretation_Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0))
; interpretation_Tm_abs_c4b312a4e2238f641c23f2519d13a266
;;; Fact-ids: Name PulseCore.Heap.refined_pre_action_as_action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(793,44-793,47); use=PulseCore.Heap.fst(793,44-793,47)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_c4b312a4e2238f641c23f2519d13a266 @u1 @x2 @u3 @x4 @x5 @x6) @x0)
     (ApplyTT @x6 @x0))
    :pattern ((ApplyTT (Tm_abs_c4b312a4e2238f641c23f2519d13a266 @u1 @x2 @u3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_c4b312a4e2238f641c23f2519d13a266))
  :named interpretation_Tm_abs_c4b312a4e2238f641c23f2519d13a266))
; kinding_Tm_arrow_0c3afbf381508f6afe5fc91e6129c4b6
;;; Fact-ids: Name PulseCore.Heap.refined_pre_action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(783,5-785,27); use=PulseCore.Heap.fst(783,5-785,27)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_arrow_0c3afbf381508f6afe5fc91e6129c4b6 @u0 @x1 @u2 @x3 @x4 @x5)
     (Tm_type (U_max @u2 (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_0c3afbf381508f6afe5fc91e6129c4b6 @u0 @x1 @u2 @x3 @x4 @x5)
       (Tm_type (U_max @u2 (U_succ @u0)))))
    :qid kinding_Tm_arrow_0c3afbf381508f6afe5fc91e6129c4b6))
  :named kinding_Tm_arrow_0c3afbf381508f6afe5fc91e6129c4b6))
; kinding_Tm_arrow_1886d2546956fa31a74bba86a2a015ba
;;; Fact-ids: Name PulseCore.Heap.erase_action_result; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(1256,33-1256,43); use=PulseCore.Heap.fst(1256,33-1261,15)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_1886d2546956fa31a74bba86a2a015ba @u0 @x1 @u2)
     (Tm_type (U_max @u0 (U_succ (U_succ @u2)))))
    :pattern
     ((HasType
       (Tm_arrow_1886d2546956fa31a74bba86a2a015ba @u0 @x1 @u2)
       (Tm_type (U_max @u0 (U_succ (U_succ @u2))))))
    :qid kinding_Tm_arrow_1886d2546956fa31a74bba86a2a015ba))
  :named kinding_Tm_arrow_1886d2546956fa31a74bba86a2a015ba))
; kinding_Tm_arrow_80bfb86ca0c982ead7c9785248077a56
;;; Fact-ids: Name PulseCore.Heap.erase_action_result; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(435,50-640,29); use=PulseCore.Heap.fst(1248,4-1248,23)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_arrow_80bfb86ca0c982ead7c9785248077a56 @u0 @x1 @u2)
     (Tm_type (U_max @u0 (U_succ @u2))))
    :pattern
     ((HasType
       (Tm_arrow_80bfb86ca0c982ead7c9785248077a56 @u0 @x1 @u2)
       (Tm_type (U_max @u0 (U_succ @u2)))))
    :qid kinding_Tm_arrow_80bfb86ca0c982ead7c9785248077a56))
  :named kinding_Tm_arrow_80bfb86ca0c982ead7c9785248077a56))
; kinding_Tm_arrow_c34f72f3b6642a6e23d216c5021c0015
;;; Fact-ids: Name PulseCore.Heap.erase_action_result; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(434,41-640,46); use=PulseCore.Heap.fst(1248,4-1248,23)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_c34f72f3b6642a6e23d216c5021c0015 @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_c34f72f3b6642a6e23d216c5021c0015 @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_c34f72f3b6642a6e23d216c5021c0015))
  :named kinding_Tm_arrow_c34f72f3b6642a6e23d216c5021c0015))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(142,9-142,13); use=FStar.Tactics.V2.Derived.fst(142,9-142,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Heap.refined_pre_action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(784,7-785,27); use=PulseCore.Heap.fst(784,7-785,27)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c1c41109de97ce322bb58bfdc0621201 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Prims.dtuple2 @u2 (U_succ @u3) @x8 (Tm_abs_d953a3405f1683da0c7c32990e0291d8 @x8 @u3 @u2 @x6)))
      (let ((@lb9 @x1))
       ;; def=PulseCore.Heap.fst(788,9-788,74); use=PulseCore.Heap.fst(788,9-788,74)
       (forall ((@x10 Term))
        (! (implies
          (HasType @x10 (PulseCore.Heap.slprop @u3))
          ;; def=PulseCore.Heap.fst(788,24-788,73); use=PulseCore.Heap.fst(788,24-788,73)
          (Valid
           ;; def=PulseCore.Heap.fst(788,24-788,73); use=PulseCore.Heap.fst(788,24-788,73)
           (PulseCore.Heap.frame_related_heaps
            @u3
            @x4
            (Prims.Mkdtuple2_@_2 @lb9)
            @x5
            (ApplyTT @x6 (Prims.Mkdtuple2_@_1 @lb9))
            @x10
            @x7)))
         :qid refinement_interpretation_Tm_refine_c1c41109de97ce322bb58bfdc0621201.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_c1c41109de97ce322bb58bfdc0621201 @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_c1c41109de97ce322bb58bfdc0621201))
  :named refinement_interpretation_Tm_refine_c1c41109de97ce322bb58bfdc0621201))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement kinding
;;; Fact-ids: Name PulseCore.Heap.refined_pre_action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(784,7-785,27); use=PulseCore.Heap.fst(784,7-785,27)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_c1c41109de97ce322bb58bfdc0621201 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type (U_max @u0 (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_refine_c1c41109de97ce322bb58bfdc0621201 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type (U_max @u0 (U_succ @u1)))))
    :qid refinement_kinding_Tm_refine_c1c41109de97ce322bb58bfdc0621201))
  :named refinement_kinding_Tm_refine_c1c41109de97ce322bb58bfdc0621201))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Heap.erase_action_result; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(1248,4-1248,23); use=PulseCore.Heap.fst(1248,4-1248,23)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=PulseCore.Heap.fst(1248,4-1248,23); use=PulseCore.Heap.fst(1248,4-1248,23)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (PulseCore.Heap.erase_action_result@tok @u0 @u1) @x2) @x3) @x4)
         @x5)
        @x6)
       (PulseCore.Heap.erase_action_result @u0 @u1 @x2 @x3 @x4 @x5 @x6))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (PulseCore.Heap.erase_action_result@tok @u0 @u1) @x2) @x3) @x4)
          @x5)
         @x6))
      :pattern ((PulseCore.Heap.erase_action_result @u0 @u1 @x2 @x3 @x4 @x5 @x6))
      :qid token_correspondence_PulseCore.Heap.erase_action_result.1))
    :pattern ((PulseCore.Heap.erase_action_result@tok @u0 @u1))
    :qid token_correspondence_PulseCore.Heap.erase_action_result))
  :named token_correspondence_PulseCore.Heap.erase_action_result))
; tot_fun_Tm_abs_866d782af79f3695a8fa3c5060b298d1
;;; Fact-ids: Name PulseCore.Heap.erase_action_result; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(1257,12-1261,15); use=PulseCore.Heap.fst(1257,12-1261,15)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (IsTotFun (Tm_abs_866d782af79f3695a8fa3c5060b298d1 @u0 @x1 @u2 @x3 @x4 @x5))
    :pattern ((Tm_abs_866d782af79f3695a8fa3c5060b298d1 @u0 @x1 @u2 @x3 @x4 @x5))
    :qid tot_fun_Tm_abs_866d782af79f3695a8fa3c5060b298d1))
  :named tot_fun_Tm_abs_866d782af79f3695a8fa3c5060b298d1))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.erase_action_result; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(1248,4-1248,23); use=PulseCore.Heap.fst(1248,4-1248,23)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 Prims.bool)
      (HasType @x3 (PulseCore.Heap.slprop @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_arrow_ada200d99071a6efc8d933c91b58b623 @x4 @u0 @u1))
      (HasType @x6 (PulseCore.Heap.action @u0 @u1 @x2 @x3 @x4 @x5)))
     (HasType
      (PulseCore.Heap.erase_action_result @u0 @u1 @x2 @x3 @x4 @x5 @x6)
      (PulseCore.Heap.action
       @u0
       @u1
       @x2
       @x3
       (FStar.Ghost.erased @u1 @x4)
       (Tm_abs_607a02ab2edd395afc830d16a31e7736 @u1 @x4 @u0 @x5))))
    :pattern ((PulseCore.Heap.erase_action_result @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_PulseCore.Heap.erase_action_result))
  :named typing_PulseCore.Heap.erase_action_result))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.refined_pre_action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(781,4-781,22); use=PulseCore.Heap.fst(781,4-781,22)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 Prims.bool)
      (HasType @x3 (PulseCore.Heap.slprop @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_arrow_ada200d99071a6efc8d933c91b58b623 @x4 @u0 @u1)))
     (HasType
      (PulseCore.Heap.refined_pre_action @u0 @u1 @x2 @x3 @x4 @x5)
      (Tm_type (U_max @u1 (U_succ @u0)))))
    :pattern ((PulseCore.Heap.refined_pre_action @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_PulseCore.Heap.refined_pre_action))
  :named typing_PulseCore.Heap.refined_pre_action))
; free var typing
;;; Fact-ids: Name PulseCore.Heap.refined_pre_action_as_action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(790,4-790,32); use=PulseCore.Heap.fst(790,4-790,32)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 Prims.bool)
      (HasType @x3 (PulseCore.Heap.slprop @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_arrow_ada200d99071a6efc8d933c91b58b623 @x4 @u0 @u1))
      (HasType @x6 (PulseCore.Heap.refined_pre_action @u0 @u1 @x2 @x3 @x4 @x5)))
     (HasType
      (PulseCore.Heap.refined_pre_action_as_action @u0 @u1 @x2 @x3 @x4 @x5 @x6)
      (PulseCore.Heap.action @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((PulseCore.Heap.refined_pre_action_as_action @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_PulseCore.Heap.refined_pre_action_as_action))
  :named typing_PulseCore.Heap.refined_pre_action_as_action))
; typing_Tm_abs_607a02ab2edd395afc830d16a31e7736
;;; Fact-ids: Name PulseCore.Heap.erase_action_result; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fsti(640,40-640,45); use=PulseCore.Heap.fst(1248,4-1248,23)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (HasType
     (Tm_abs_607a02ab2edd395afc830d16a31e7736 @u0 @x1 @u2 @x3)
     (Tm_arrow_80bfb86ca0c982ead7c9785248077a56 @u0 @x1 @u2))
    :pattern ((Tm_abs_607a02ab2edd395afc830d16a31e7736 @u0 @x1 @u2 @x3))
    :qid typing_Tm_abs_607a02ab2edd395afc830d16a31e7736))
  :named typing_Tm_abs_607a02ab2edd395afc830d16a31e7736))
; typing_Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0
;;; Fact-ids: Name PulseCore.Heap.erase_action_result; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(785,8-785,26); use=PulseCore.Heap.fst(785,8-785,26)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (HasType
     (Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0 @u0 @x1 @u2 @x3)
     (Tm_arrow_1886d2546956fa31a74bba86a2a015ba @u0 @x1 @u2))
    :pattern ((Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0 @u0 @x1 @u2 @x3))
    :qid typing_Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0))
  :named typing_Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0))
; typing_Tm_abs_c4b312a4e2238f641c23f2519d13a266
;;; Fact-ids: Name PulseCore.Heap.refined_pre_action_as_action; Namespace PulseCore.Heap
(assert
 (! ;; def=PulseCore.Heap.fst(793,44-793,47); use=PulseCore.Heap.fst(793,44-793,47)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_c4b312a4e2238f641c23f2519d13a266 @u0 @x1 @u2 @x3 @x4 @x5)
     (Tm_arrow_8cd2461ae5329a7c6c5b3d8988cb33ac @u0 @x1 @u2 @x3 @x4))
    :pattern ((Tm_abs_c4b312a4e2238f641c23f2519d13a266 @u0 @x1 @u2 @x3 @x4 @x5))
    :qid typing_Tm_abs_c4b312a4e2238f641c23f2519d13a266))
  :named typing_Tm_abs_c4b312a4e2238f641c23f2519d13a266))
(push) ;; push{1
; universe local constant
(declare-fun uu___304 () Universe)
; universe local constant
(declare-fun uu___305 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)








; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (PulseCore.Heap.erase_action_result @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (PulseCore.Heap.erase_action_result@tok @u0 @u1) @x2) @x3) @x4)
       @x5)
      @x6))
    :pattern ((PulseCore.Heap.erase_action_result @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid @kick_partial_app_3b082a2f928074ca26123cb7f8db5dda))
  :named @kick_partial_app_3b082a2f928074ca26123cb7f8db5dda))


; Encoding query formula : forall (immut: Prims.bool)
;   (fp: PulseCore.Heap.slprop)
;   (a: Type)
;   (fp': (_: a -> PulseCore.Heap.slprop))
;   (act: PulseCore.Heap.action fp a fp')
;   (h: PulseCore.Heap.full_hheap fp)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   forall (b: x: a & PulseCore.Heap.full_hheap (fp' x)).
;     act h == b ==>
;     (forall (b: a) (b: PulseCore.Heap.full_hheap (fp' b)).
;         b == (| b, b |) ==>
;         (forall (b: x: FStar.Ghost.erased a & PulseCore.Heap.full_hheap (fp' x)).
;             PulseCore.Heap.erase_action_result act h == b ==>
;             (forall (b: FStar.Ghost.erased a) (b: PulseCore.Heap.full_hheap (fp' b)).
;                 b == (| b, b |) ==>
;                 b == b ==>
;                 (PulseCore.Heap.interp (fp' b) b ==> PulseCore.Heap.interp (fp' b) b) /\
;                 (PulseCore.Heap.full_heap_pred b ==>
;                   PulseCore.Heap.full_heap_pred b \/ PulseCore.Heap.full_heap_pred b) /\
;                 (forall (any_result: PulseCore.Heap.full_hheap (fp' b)).
;                     b == any_result ==>
;                     PulseCore.Heap.full_heap_pred b ==>
;                     PulseCore.Heap.full_heap_pred b \/ PulseCore.Heap.full_heap_pred b))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val PulseCore.Heap.erase_action_result_identity’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=PulseCore.Heap.fsti(642,0-653,1); use=PulseCore.Heap.fsti(642,0-653,1)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 Prims.bool)
       (HasType @x1 (PulseCore.Heap.slprop uu___304))
       (HasType @x2 (Tm_type uu___305))
       (HasType @x3 (Tm_arrow_ada200d99071a6efc8d933c91b58b623 @x2 uu___304 uu___305))
       (HasType @x4 (PulseCore.Heap.action uu___304 uu___305 @x0 @x1 @x2 @x3))
       (HasType @x5 (PulseCore.Heap.full_hheap uu___304 @x1))
       (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap.fsti(649,8-653,1)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType
           @x7
           (Prims.dtuple2
            uu___305
            (U_succ uu___304)
            @x2
            (Tm_abs_d953a3405f1683da0c7c32990e0291d8 @x2 uu___304 uu___305 @x3)))
          ;; def=PulseCore.Heap.fsti(650,8-650,27); use=PulseCore.Heap.fsti(650,8-650,27)
          (= (ApplyTT @x4 @x5) @x7))
         ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap.fsti(649,8-653,1)
         (forall ((@x8 Term))
          (! (implies
            (HasType @x8 @x2)
            ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap.fsti(649,8-653,1)
            (forall ((@x9 Term))
             (! (implies
               (and
                (HasType @x9 (PulseCore.Heap.full_hheap uu___304 (ApplyTT @x3 @x8)))
                ;; def=PulseCore.Heap.fsti(650,8-650,19); use=PulseCore.Heap.fsti(650,8-650,19)
                (=
                 @x7
                 (Prims.Mkdtuple2
                  uu___305
                  (U_succ uu___304)
                  @x2
                  (Tm_abs_d953a3405f1683da0c7c32990e0291d8 @x2 uu___304 uu___305 @x3)
                  @x8
                  @x9)))
               ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap.fsti(649,8-653,1)
               (forall ((@x10 Term))
                (! (implies
                  (and
                   (HasType
                    @x10
                    (Prims.dtuple2
                     uu___305
                     (U_succ uu___304)
                     (FStar.Ghost.erased uu___305 @x2)
                     (Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0 uu___305 @x2 uu___304 @x3)))
                   ;; def=PulseCore.Heap.fsti(651,8-651,47); use=PulseCore.Heap.fsti(651,8-651,47)
                   (=
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT (PulseCore.Heap.erase_action_result@tok uu___304 uu___305) @x0)
                         @x1)
                        @x2)
                       @x3)
                      @x4)
                     @x5)
                    @x10))
                  ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap.fsti(649,8-653,1)
                  (forall ((@x11 Term))
                   (! (implies
                     (HasType @x11 (FStar.Ghost.erased uu___305 @x2))
                     ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap.fsti(649,8-653,1)
                     (forall ((@x12 Term))
                      (! (implies
                        (and
                         (HasType
                          @x12
                          (PulseCore.Heap.full_hheap
                           uu___304
                           (ApplyTT @x3 (FStar.Ghost.reveal uu___305 @x2 @x11))))
                         ;; def=PulseCore.Heap.fsti(651,8-651,19); use=PulseCore.Heap.fsti(651,8-651,19)
                         (=
                          @x10
                          (Prims.Mkdtuple2
                           uu___305
                           (U_succ uu___304)
                           (FStar.Ghost.erased uu___305 @x2)
                           (Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0 uu___305 @x2 uu___304 @x3)
                           @x11
                           @x12))
                         ;; def=PulseCore.Heap.fsti(652,4-652,17); use=PulseCore.Heap.fsti(652,4-652,17)
                         (= @x8 (FStar.Ghost.reveal uu___305 @x2 @x11)))
                        ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap.fsti(652,4-652,29)
                        (and
                         (implies
                          ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fsti(652,21-652,23)
                          (Valid
                           ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fsti(652,21-652,23)
                           (PulseCore.Heap.interp uu___304 (ApplyTT @x3 @x8) @x9))
                          ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fsti(652,21-652,23)
                          (or
                           label_1
                           ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fsti(652,21-652,23)
                           (Valid
                            ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fsti(652,21-652,23)
                            (PulseCore.Heap.interp
                             uu___304
                             (ApplyTT @x3 (FStar.Ghost.reveal uu___305 @x2 @x11))
                             @x9))))
                         (implies
                          ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fsti(652,21-652,23)
                          (Valid
                           ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fsti(652,21-652,23)
                           (PulseCore.Heap.full_heap_pred uu___304 @x9))
                          ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fsti(652,21-652,23)
                          (or
                           label_2
                           ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fsti(652,21-652,23)
                           (Valid
                            ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fsti(652,21-652,23)
                            (PulseCore.Heap.full_heap_pred uu___304 @x9))
                           ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fsti(652,21-652,23)
                           (Valid
                            ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fsti(652,21-652,23)
                            (PulseCore.Heap.full_heap_pred uu___304 @x9))))
                         ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap.fsti(652,4-652,29)
                         (forall ((@x13 Term))
                          (! (implies
                            (and
                             (HasType @x13 (PulseCore.Heap.full_hheap uu___304 (ApplyTT @x3 @x8)))
                             ;; def=Prims.fst(160,41-160,42); use=PulseCore.Heap.fsti(652,4-652,29)
                             (= @x9 @x13)
                             ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fsti(652,27-652,29)
                             (Valid
                              ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fsti(652,27-652,29)
                              (PulseCore.Heap.full_heap_pred uu___304 @x12)))
                            ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fsti(652,27-652,29)
                            (or
                             label_3
                             ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fsti(652,27-652,29)
                             (Valid
                              ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fsti(652,27-652,29)
                              (PulseCore.Heap.full_heap_pred uu___304 @x12))
                             ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fsti(652,27-652,29)
                             (Valid
                              ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fsti(652,27-652,29)
                              (PulseCore.Heap.full_heap_pred uu___304 @x12))))
                           :qid @query.7))))
                       :qid @query.6)))
                    :qid @query.5)))
                 :qid @query.4)))
              :qid @query.3)))
           :qid @query.2)))
        :qid @query.1)))
     :qid @query)))
  :named @query))
(set-option :rlimit 10000000)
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

; QUERY ID: (PulseCore.Heap.erase_action_result_identity, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___304 () Universe)
; universe local constant
(declare-fun uu___305 () Universe)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)








; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (PulseCore.Heap.erase_action_result @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (PulseCore.Heap.erase_action_result@tok @u0 @u1) @x2) @x3) @x4)
       @x5)
      @x6))
    :pattern ((PulseCore.Heap.erase_action_result @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid @kick_partial_app_3b082a2f928074ca26123cb7f8db5dda))
  :named @kick_partial_app_3b082a2f928074ca26123cb7f8db5dda))



; Encoding query formula : forall (immut: Prims.bool)
;   (fp: PulseCore.Heap.slprop)
;   (a: Type)
;   (fp': (_: a -> PulseCore.Heap.slprop))
;   (act: PulseCore.Heap.action fp a fp')
;   (h: PulseCore.Heap.full_hheap fp).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       forall (b: x: a & PulseCore.Heap.full_hheap (fp' x)).
;         act h == b ==>
;         (forall (b: a) (b: PulseCore.Heap.full_hheap (fp' b)).
;             b == (| b, b |) ==>
;             (forall (b: x: FStar.Ghost.erased a & PulseCore.Heap.full_hheap (fp' x)).
;                 PulseCore.Heap.erase_action_result act h == b ==>
;                 (forall (b: FStar.Ghost.erased a) (b: PulseCore.Heap.full_hheap (fp' b)).
;                     b == (| b, b |) ==>
;                     b == b ==>
;                     (PulseCore.Heap.interp (fp' b) b ==> PulseCore.Heap.interp (fp' b) b) /\
;                     (PulseCore.Heap.full_heap_pred b ==>
;                       PulseCore.Heap.full_heap_pred b \/ PulseCore.Heap.full_heap_pred b) /\
;                     (forall (any_result: PulseCore.Heap.full_hheap (fp' b)).
;                         b == any_result ==>
;                         PulseCore.Heap.full_heap_pred b ==>
;                         PulseCore.Heap.full_heap_pred b \/ PulseCore.Heap.full_heap_pred b))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           (let (| x , h1 |) = act h in
;             (let (| y , h2 |) = PulseCore.Heap.erase_action_result act h in
;               x == y /\ h1 == h2)
;             <:
;             Prims.prop) ==>
;           p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let erase_action_result_identity’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 Prims.bool)
       (HasType @x1 (PulseCore.Heap.slprop uu___304))
       (HasType @x2 (Tm_type uu___305))
       (HasType @x3 (Tm_arrow_ada200d99071a6efc8d933c91b58b623 @x2 uu___304 uu___305))
       (HasType @x4 (PulseCore.Heap.action uu___304 uu___305 @x0 @x1 @x2 @x3))
       (HasType @x5 (PulseCore.Heap.full_hheap uu___304 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=PulseCore.Heap.fst(1277,2-1277,4); use=PulseCore.Heap.fst(1277,2-1277,4)
       (forall ((@x6 Term))
        (! (implies
          (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap.fst(1277,2-1277,4)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType
               @x7
               (Prims.dtuple2
                uu___305
                (U_succ uu___304)
                @x2
                (Tm_abs_d953a3405f1683da0c7c32990e0291d8 @x2 uu___304 uu___305 @x3)))
              ;; def=PulseCore.Heap.fst(1273,8-1273,27); use=PulseCore.Heap.fst(1277,2-1277,4)
              (= (ApplyTT @x4 @x5) @x7))
             ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap.fst(1277,2-1277,4)
             (forall ((@x8 Term))
              (! (implies
                (HasType @x8 @x2)
                ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap.fst(1277,2-1277,4)
                (forall ((@x9 Term))
                 (! (implies
                   (and
                    (HasType @x9 (PulseCore.Heap.full_hheap uu___304 (ApplyTT @x3 @x8)))
                    ;; def=PulseCore.Heap.fst(1273,8-1273,19); use=PulseCore.Heap.fst(1277,2-1277,4)
                    (=
                     @x7
                     (Prims.Mkdtuple2
                      uu___305
                      (U_succ uu___304)
                      @x2
                      (Tm_abs_d953a3405f1683da0c7c32990e0291d8 @x2 uu___304 uu___305 @x3)
                      @x8
                      @x9)))
                   ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap.fst(1277,2-1277,4)
                   (forall ((@x10 Term))
                    (! (implies
                      (and
                       (HasType
                        @x10
                        (Prims.dtuple2
                         uu___305
                         (U_succ uu___304)
                         (FStar.Ghost.erased uu___305 @x2)
                         (Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0 uu___305 @x2 uu___304 @x3)))
                       ;; def=PulseCore.Heap.fst(1274,8-1274,47); use=PulseCore.Heap.fst(1277,2-1277,4)
                       (=
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT (PulseCore.Heap.erase_action_result@tok uu___304 uu___305) @x0)
                             @x1)
                            @x2)
                           @x3)
                          @x4)
                         @x5)
                        @x10))
                      ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap.fst(1277,2-1277,4)
                      (forall ((@x11 Term))
                       (! (implies
                         (HasType @x11 (FStar.Ghost.erased uu___305 @x2))
                         ;; def=Prims.fst(381,28-381,49); use=PulseCore.Heap.fst(1277,2-1277,4)
                         (forall ((@x12 Term))
                          (! (implies
                            (and
                             (HasType
                              @x12
                              (PulseCore.Heap.full_hheap
                               uu___304
                               (ApplyTT @x3 (FStar.Ghost.reveal uu___305 @x2 @x11))))
                             ;; def=PulseCore.Heap.fst(1274,8-1274,19); use=PulseCore.Heap.fst(1277,2-1277,4)
                             (=
                              @x10
                              (Prims.Mkdtuple2
                               uu___305
                               (U_succ uu___304)
                               (FStar.Ghost.erased uu___305 @x2)
                               (Tm_abs_b81d5cd7797106f0c00ecafbf4c4f5d0 uu___305 @x2 uu___304 @x3)
                               @x11
                               @x12))
                             ;; def=PulseCore.Heap.fst(1275,4-1275,17); use=PulseCore.Heap.fst(1277,2-1277,4)
                             (= @x8 (FStar.Ghost.reveal uu___305 @x2 @x11)))
                            ;; def=Prims.fst(427,77-427,89); use=PulseCore.Heap.fst(1277,2-1277,4)
                            (and
                             (implies
                              ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1277,2-1277,4)
                              (Valid
                               ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1277,2-1277,4)
                               (PulseCore.Heap.interp uu___304 (ApplyTT @x3 @x8) @x9))
                              ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1275,21-1275,23)
                              (or
                               label_1
                               ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1277,2-1277,4)
                               (Valid
                                ;; def=PulseCore.Heap.fsti(190,39-190,49); use=PulseCore.Heap.fst(1277,2-1277,4)
                                (PulseCore.Heap.interp
                                 uu___304
                                 (ApplyTT @x3 (FStar.Ghost.reveal uu___305 @x2 @x11))
                                 @x9))))
                             (implies
                              ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fst(1277,2-1277,4)
                              (Valid
                               ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fst(1277,2-1277,4)
                               (PulseCore.Heap.full_heap_pred uu___304 @x9))
                              ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fst(1275,21-1275,23)
                              (or
                               label_2
                               ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fst(1277,2-1277,4)
                               (Valid
                                ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fst(1277,2-1277,4)
                                (PulseCore.Heap.full_heap_pred uu___304 @x9))
                               ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fst(1277,2-1277,4)
                               (Valid
                                ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fst(1277,2-1277,4)
                                (PulseCore.Heap.full_heap_pred uu___304 @x9))))
                             ;; def=Prims.fst(419,66-419,102); use=PulseCore.Heap.fst(1277,2-1277,4)
                             (forall ((@x13 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x13
                                  (PulseCore.Heap.full_hheap uu___304 (ApplyTT @x3 @x8)))
                                 ;; def=Prims.fst(160,41-160,42); use=PulseCore.Heap.fst(1277,2-1277,4)
                                 (= @x9 @x13)
                                 ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fst(1277,2-1277,4)
                                 (Valid
                                  ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fst(1277,2-1277,4)
                                  (PulseCore.Heap.full_heap_pred uu___304 @x12)))
                                ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fst(1275,27-1275,29)
                                (or
                                 label_3
                                 ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fst(1277,2-1277,4)
                                 (Valid
                                  ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fst(1277,2-1277,4)
                                  (PulseCore.Heap.full_heap_pred uu___304 @x12))
                                 ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fst(1277,2-1277,4)
                                 (Valid
                                  ;; def=PulseCore.Heap.fsti(387,33-387,49); use=PulseCore.Heap.fst(1277,2-1277,4)
                                  (PulseCore.Heap.full_heap_pred uu___304 @x12))))
                               :qid @query.8))))
                           :qid @query.7)))
                        :qid @query.6)))
                     :qid @query.5)))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=PulseCore.Heap.fst(1277,2-1277,4)
           (forall ((@x7 Term))
            (! (implies
              (and
               (or label_4 (HasType @x7 Prims.unit))
               (let ((@lb8 (ApplyTT @x4 @x5)))
                (let
                  ((@lb9
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT (PulseCore.Heap.erase_action_result@tok uu___304 uu___305) @x0)
                         @x1)
                        @x2)
                       @x3)
                      @x4)
                     @x5)))
                 ;; def=PulseCore.Heap.fst(1275,4-1275,29); use=PulseCore.Heap.fst(1277,2-1277,4)
                 (and
                  ;; def=PulseCore.Heap.fst(1275,4-1275,17); use=PulseCore.Heap.fst(1277,2-1277,4)
                  (or
                   label_5
                   ;; def=PulseCore.Heap.fst(1275,4-1275,17); use=PulseCore.Heap.fst(1277,2-1277,4)
                   (=
                    (Prims.Mkdtuple2_@_1 @lb8)
                    (FStar.Ghost.reveal uu___305 @x2 (Prims.Mkdtuple2_@_1 @lb9))))
                  ;; def=PulseCore.Heap.fst(1275,21-1275,29); use=PulseCore.Heap.fst(1277,2-1277,4)
                  (or
                   label_6
                   ;; def=PulseCore.Heap.fst(1275,21-1275,29); use=PulseCore.Heap.fst(1277,2-1277,4)
                   (= (Prims.Mkdtuple2_@_2 @lb8) (Prims.Mkdtuple2_@_2 @lb9)))))))
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1277,2-1277,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1277,2-1277,4)
               (ApplyTT @x6 @x7)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1277,2-1277,4)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=PulseCore.Heap.fst(1277,2-1277,4)
                (ApplyTT @x6 @x7)))
             :qid @query.10)))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x7 Term))
           (! (implies
             (HasType @x7 Prims.unit)
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
              (ApplyTT @x6 @x7)))
            :qid @query.11)))
         :qid @query.9))))
     :qid @query)))
  :named @query))
(set-option :rlimit 10000000)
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

; QUERY ID: (PulseCore.Heap.erase_action_result_identity, 2)
; STATUS: unsat
