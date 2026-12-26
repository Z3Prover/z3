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

(declare-fun FStar.List.Tot.Base.length (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.length.fuel_instrumented (Fuel Universe Term Term) Term)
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
(declare-fun FStar.Preorder.preorder (Universe Term) Term)
(declare-fun FStar.Preorder.preorder_rel (Universe Term Term) Term)
(declare-fun FStar.Preorder.reflexive (Universe Term Term) Term)
(declare-fun FStar.Preorder.relation (Universe Term) Term)
(declare-fun FStar.Preorder.transitive (Universe Term Term) Term)
(declare-fun FStar.Range.range (Dummy_sort) Term)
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
(declare-fun Prims.__proj__Cons__item__hd (Universe Term Term) Term)
(declare-fun Prims.__proj__Cons__item__tl (Universe Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.l_or (Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.op_Star_Star (Term Term) Term)
(declare-fun Pulse.Lib.Core.op_exists_Star (Universe Term Term) Term)
(declare-fun Pulse.Lib.Core.pure (Term) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
(declare-fun Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref () Term)
(declare-fun Pulse.Lib.GhostPCMReference.ghost_pcm_ref (Universe Term Term) Term)
(declare-fun Pulse.Lib.GhostPCMReference.gref (Universe Term Term) Term)
(declare-fun Pulse.Lib.GhostPCMReference.pts_to (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.MonotonicGhostRef.mref (Term Term) Term)
(declare-fun Pulse.Lib.MonotonicGhostRef.pts_to_pred (Universe Term Term Term Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.fp_pcm (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.pcm_carrier (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.pcm_composable (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.pcm_composable@tok (Universe) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.pcm_one (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.pcm_op (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.pcm_op@tok (Universe) Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
(declare-fun PulseCore.Preorder.curval (Universe Term Term Term) Term)
(declare-fun PulseCore.Preorder.extends (Universe Term Term) Term)
(declare-fun PulseCore.Preorder.extends@tok (Universe) Term)
(declare-fun PulseCore.Preorder.extends_ (Universe Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun PulseCore.Preorder.extends_.fuel_instrumented (Fuel Universe Term Term Term Term) Term)
(declare-fun PulseCore.Preorder.extends_@tok (Universe) Term)
(declare-fun PulseCore.Preorder.hist (Universe Term Term) Term)
(declare-fun PulseCore.Preorder.p_composable (Universe Term Term) Term)
(declare-fun PulseCore.Preorder.p_composable@tok (Universe) Term)
(declare-fun PulseCore.Preorder.p_op (Universe Term Term Term Term) Term)
(declare-fun PulseCore.Preorder.p_op@tok (Universe) Term)
(declare-fun PulseCore.Preorder.qhistory (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun PulseCore.Preorder.qhistory.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun PulseCore.Preorder.vhist (Universe Term Term) Term)
(declare-fun Tm_abs_2731b09397256d9a47374d9f82e2d034 (Term Universe Term) Term)
(declare-fun Tm_abs_4d7461c84c1410d28d3e23e60453127f (Universe Term Term) Term)
(declare-fun Tm_abs_5fa10f0f276cff829eebea92291b7a59 (Universe Term Term) Term)
(declare-fun Tm_abs_6f2c9ea719ecf88d2ce384efd59f3d20 (Universe Term Term) Term)
(declare-fun Tm_abs_b402a0755c8a9078b07ea118441825c6 (Universe Term Term) Term)
(declare-fun Tm_abs_c1c338e0740cd918cd4bf02eb9236389 (Universe Term Term) Term)
(declare-fun Tm_abs_c21cc9bf50cd4a59ab6919d038a55184 (Universe Term Term) Term)
(declare-fun Tm_abs_cafb707b7f037edb87efddab40dde2b8 (Term Universe Term) Term)
(declare-fun Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734 (Universe Term Term) Term)
(declare-fun Tm_abs_dee702e12f23a86ceb02d2057cb9c94e (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_e0f4762bfbd4803896d91b951f187426 (Term Universe Term Term) Term)
; FStar.Preorder.preorder (hist q)
(declare-fun Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172 (Universe) Term)
; h0: hist q -> h1: hist q -> Prims.prop
(declare-fun Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43 (Universe) Term)
; x: a -> y: a -> z: a{p.composable y z /\ p.composable x (p.op y z)}   -> FStar.Pervasives.Lemma     (ensures p.composable x y /\ p.composable (p.op x y) z /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d (Term Universe Term) Term)
; x: a -> FStar.Pervasives.Lemma (ensures p.composable x p.one /\ p.op x p.one == x)
(declare-fun Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e (Term Universe Term) Term)
; q: FStar.Preorder.preorder a -> FStar.PCM.symrel (hist q)
(declare-fun Tm_arrow_8d384c1f201d4e3900b33303cc801bc8 (Universe) Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; p: FStar.Preorder.preorder a -> x: pcm_carrier p -> y: pcm_carrier p {pcm_composable p x y}   -> pcm_carrier p
(declare-fun Tm_arrow_a156be3f8e19cf57bf16fc6fba703653 (Universe) Term)
; x0: pcm_carrier p -> x1: pcm_carrier p -> Prims.prop
(declare-fun Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83 (Universe Term Term) Term)
; _: pcm_carrier p -> Prims.prop
(declare-fun Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d (Universe Term Term) Term)
; projectee: pcm' a -> x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_b3fac581c29dc335883c32c911e60a35 (Universe) Term)
; x: hist q -> y: hist q -> Prims.prop
(declare-fun Tm_arrow_bba605a74b44ed1489e475ecb5b72988 (Universe Term Term) Term)
; projectee: pcm' a -> symrel a
(declare-fun Tm_arrow_c71e8e57f344346f459228466fb8d275 (Universe) Term)
; p: FStar.Preorder.preorder a -> FStar.PCM.symrel (pcm_carrier p)
(declare-fun Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5 (Universe) Term)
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
; q: FStar.Preorder.preorder a -> x: hist q -> y: hist q {p_composable q x y} -> hist q
(declare-fun Tm_arrow_fd48b904c968fa832ef16b8201dd2eff (Universe) Term)
(declare-fun Tm_refine_008234c63858379db49cc5ea2545247b (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_0c9cc7066f159da9f2304f36bc009670 (Universe Term Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
(declare-fun Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1 (Universe Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7 (Universe Term Term) Term)
(declare-fun Tm_refine_b12092c65c1c48799fb8f0642b431935 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b8db5a672f5081a8d8af76d8f5919128 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 (Universe Term Term Term) Term)
(declare-fun Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db (Universe Term) Term)
(declare-fun Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a (Universe Term) Term)
(declare-fun Tm_refine_e999f29571cb29862018b18f47c1eeaf (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_f001a15dbb3398df80eb881866d70917 (Universe Term Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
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
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.length @u0 @x1 @x2)
     (FStar.List.Tot.Base.length.fuel_instrumented MaxFuel @u0 @x1 @x2))
    :pattern ((FStar.List.Tot.Base.length @u0 @x1 @x2))
    :qid @fuel_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name PulseCore.Preorder.extends'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(97,8-97,16); use=PulseCore.Preorder.fst(97,8-97,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4)
     (PulseCore.Preorder.extends_.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3 @x4))
    :pattern ((PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4))
    :qid @fuel_correspondence_PulseCore.Preorder.extends_.fuel_instrumented))
  :named @fuel_correspondence_PulseCore.Preorder.extends_.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name PulseCore.Preorder.qhistory; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(87,8-87,16); use=PulseCore.Preorder.fst(87,8-87,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.Preorder.qhistory @u0 @x1 @x2 @x3)
     (PulseCore.Preorder.qhistory.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((PulseCore.Preorder.qhistory @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_PulseCore.Preorder.qhistory.fuel_instrumented))
  :named @fuel_correspondence_PulseCore.Preorder.qhistory.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
     (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.length.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.length.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name PulseCore.Preorder.extends'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(97,8-97,16); use=PulseCore.Preorder.fst(97,8-97,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (PulseCore.Preorder.extends_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
     (PulseCore.Preorder.extends_.fuel_instrumented ZFuel @u1 @x2 @x3 @x4 @x5))
    :pattern ((PulseCore.Preorder.extends_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid @fuel_irrelevance_PulseCore.Preorder.extends_.fuel_instrumented))
  :named @fuel_irrelevance_PulseCore.Preorder.extends_.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name PulseCore.Preorder.qhistory; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(87,8-87,16); use=PulseCore.Preorder.fst(87,8-87,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Preorder.qhistory.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (PulseCore.Preorder.qhistory.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((PulseCore.Preorder.qhistory.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_PulseCore.Preorder.qhistory.fuel_instrumented))
  :named @fuel_irrelevance_PulseCore.Preorder.qhistory.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_133f5cacb461a708cb284ebfb532d345))
  :named @kick_partial_app_133f5cacb461a708cb284ebfb532d345))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.pcm_of_preorder; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_1c2998d68b8f34c2633cb513e0fbe1eb))
  :named @kick_partial_app_1c2998d68b8f34c2633cb513e0fbe1eb))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_1ea547c2d46b4b5e98f7f9e32454de1b))
  :named @kick_partial_app_1ea547c2d46b4b5e98f7f9e32454de1b))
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
;;; Fact-ids: Name PulseCore.Preorder.pcm_history; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_41fa6f71109dac2744b94f883c16b6b6))
  :named @kick_partial_app_41fa6f71109dac2744b94f883c16b6b6))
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
;;; Fact-ids: Name PulseCore.Preorder.p_op_extends; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.p_composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.p_composable @u0 @x1 @x2))
    :qid @kick_partial_app_47ffb6d36241979fc64bc32142a5c79f))
  :named @kick_partial_app_47ffb6d36241979fc64bc32142a5c79f))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_op; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (Pulse.Lib.PCM.FractionalPreorder.pcm_composable@tok @u0) @x1) @x2))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2))
    :qid @kick_partial_app_4bc3306d555d011f85c2a5af8c221ad5))
  :named @kick_partial_app_4bc3306d555d011f85c2a5af8c221ad5))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.extend_history; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_5b7aa296a0e44edafd68c2a9d0406d8c))
  :named @kick_partial_app_5b7aa296a0e44edafd68c2a9d0406d8c))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.history_composable; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_5f1c21b48ea36e970fd3b9fa2d3b7752))
  :named @kick_partial_app_5f1c21b48ea36e970fd3b9fa2d3b7752))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_5ff67e3670f6ed01cc2a6f291eb760ff))
  :named @kick_partial_app_5ff67e3670f6ed01cc2a6f291eb760ff))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.p_op_extends; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_60072826180b1188fc723ea8aa3ac356))
  :named @kick_partial_app_60072826180b1188fc723ea8aa3ac356))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.p_op_nil; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.p_composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.p_composable @u0 @x1 @x2))
    :qid @kick_partial_app_62afeb7c1dfadf5ac7eb2857272bd163))
  :named @kick_partial_app_62afeb7c1dfadf5ac7eb2857272bd163))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.pcm_history_preorder; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_63df1c635f3bb61f814cd306b213272c))
  :named @kick_partial_app_63df1c635f3bb61f814cd306b213272c))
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
;;; Fact-ids: Name PulseCore.Preorder.pcm_of_preorder; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_78f0e864992f0b123370bd9fe2df3a0d))
  :named @kick_partial_app_78f0e864992f0b123370bd9fe2df3a0d))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.extends_related_head; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_7e9c8ee2d8c7d2a4e39ca6db37881efe))
  :named @kick_partial_app_7e9c8ee2d8c7d2a4e39ca6db37881efe))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_pcm'; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.pcm_op @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.FractionalPreorder.pcm_op@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_op @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_83f300bd214cc4b6a9500a5788a70a9e))
  :named @kick_partial_app_83f300bd214cc4b6a9500a5788a70a9e))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.extends_length_eq; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_873d26e96dd7d9ec0aa1a1cc4943f09c))
  :named @kick_partial_app_873d26e96dd7d9ec0aa1a1cc4943f09c))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_889d5f5749cb6d61b19812dc6e68318b))
  :named @kick_partial_app_889d5f5749cb6d61b19812dc6e68318b))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.p; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.p_op@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_95f5ea4cb3d4cd2303b0aa056913e23c))
  :named @kick_partial_app_95f5ea4cb3d4cd2303b0aa056913e23c))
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
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_960391274b1ae0a3531d5d9db4d4e7c5))
  :named @kick_partial_app_960391274b1ae0a3531d5d9db4d4e7c5))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.history_composable; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.p_composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.p_composable @u0 @x1 @x2))
    :qid @kick_partial_app_99d7195c6409758b4a1f1412fe91c303))
  :named @kick_partial_app_99d7195c6409758b4a1f1412fe91c303))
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
;;; Fact-ids: Name PulseCore.Preorder.extends; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends_@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_d46cc171c8666ebc7ef84e6c489fdfc1))
  :named @kick_partial_app_d46cc171c8666ebc7ef84e6c489fdfc1))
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
;;; Fact-ids: Name PulseCore.Preorder.extends_disjunction; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_dd84920438b22605b5660cef42fb2398))
  :named @kick_partial_app_dd84920438b22605b5660cef42fb2398))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_df80cf7ebdca4623ce8988967918ecff))
  :named @kick_partial_app_df80cf7ebdca4623ce8988967918ecff))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.p_composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.p_composable @u0 @x1 @x2))
    :qid @kick_partial_app_e6dff020e9b7e794d34f1129df60373f))
  :named @kick_partial_app_e6dff020e9b7e794d34f1129df60373f))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_fce076db876d2295d13a34e938115000))
  :named @kick_partial_app_fce076db876d2295d13a34e938115000))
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
; interpretation_Tm_arrow_a156be3f8e19cf57bf16fc6fba703653
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_op; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a156be3f8e19cf57bf16fc6fba703653 @u1))
     (and
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
          (HasType @x4 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u1 @x2 @x3))
          (HasType @x5 (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u1 @x2 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid
         Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a156be3f8e19cf57bf16fc6fba703653.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a156be3f8e19cf57bf16fc6fba703653.2))
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Preorder.preorder @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a156be3f8e19cf57bf16fc6fba703653.3))
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
          (HasType @x4 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u1 @x2 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid
         Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a156be3f8e19cf57bf16fc6fba703653.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a156be3f8e19cf57bf16fc6fba703653 @u1)))
    :qid Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a156be3f8e19cf57bf16fc6fba703653))
  :named Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a156be3f8e19cf57bf16fc6fba703653))
; interpretation_Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,53-28,68); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,53-28,68)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83 @u1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,53-28,68); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,53-28,68)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u1 @x2 @x3))
          (HasType @x5 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid
         Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,53-28,68); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,53-28,68)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u1 @x2 @x3))
         (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83 @u1 @x2 @x3)))
    :qid Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83))
  :named Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83))
; interpretation_Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_pcm; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(51,44-51,59); use=Pulse.Lib.PCM.FractionalPreorder.fst(82,2-87,27)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d @u1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(51,44-51,59); use=Pulse.Lib.PCM.FractionalPreorder.fst(82,2-87,27)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d @u1 @x2 @x3)))
    :qid Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d))
  :named Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d))
; interpretation_Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,23-28,68); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,23-28,68)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5 @u1))
     (and
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,23-28,68); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,23-28,68)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Preorder.preorder @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (FStar.PCM.symrel @u1 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u1 @x2 @x3))))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,23-28,68); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,23-28,68)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5 @u1)))
    :qid Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5))
  :named Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5))
; interpretation_Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172
;;; Fact-ids: Name PulseCore.Preorder.extends; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(110,17-110,62); use=PulseCore.Preorder.fst(110,17-110,62)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172 @u1))
     (and
      ;; def=PulseCore.Preorder.fst(110,17-110,62); use=PulseCore.Preorder.fst(110,17-110,62)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Preorder.preorder @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (FStar.Preorder.preorder @u1 (PulseCore.Preorder.hist @u1 @x2 @x3))))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Preorder.fst(110,17-110,62); use=PulseCore.Preorder.fst(110,17-110,62)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172 @u1)))
    :qid PulseCore.Preorder_interpretation_Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172))
  :named PulseCore.Preorder_interpretation_Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172))
; interpretation_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43
;;; Fact-ids: Name PulseCore.Preorder.extends'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(97,22-97,61); use=PulseCore.Preorder.fst(97,22-98,26)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43 @u1))
     (and
      ;; def=PulseCore.Preorder.fst(97,22-97,61); use=PulseCore.Preorder.fst(97,22-98,26)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
          (HasType @x4 (PulseCore.Preorder.hist @u1 @x2 @x3))
          (HasType @x5 (PulseCore.Preorder.hist @u1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Preorder.fst(97,22-97,61); use=PulseCore.Preorder.fst(97,22-98,26)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43.2))
      ;; def=PulseCore.Preorder.fst(97,22-97,61); use=PulseCore.Preorder.fst(97,22-98,26)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Preorder.preorder @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43.3))
      ;; def=PulseCore.Preorder.fst(97,22-97,61); use=PulseCore.Preorder.fst(97,22-98,26)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
          (HasType @x4 (PulseCore.Preorder.hist @u1 @x2 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43 @u1)))
    :qid PulseCore.Preorder_interpretation_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43))
  :named PulseCore.Preorder_interpretation_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43))
; interpretation_Tm_arrow_8d384c1f201d4e3900b33303cc801bc8
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(126,22-126,64); use=PulseCore.Preorder.fst(126,22-126,64)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8d384c1f201d4e3900b33303cc801bc8 @u1))
     (and
      ;; def=PulseCore.Preorder.fst(126,22-126,64); use=PulseCore.Preorder.fst(126,22-126,64)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Preorder.preorder @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (FStar.PCM.symrel @u1 (PulseCore.Preorder.hist @u1 @x2 @x3))))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_8d384c1f201d4e3900b33303cc801bc8.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Preorder.fst(126,22-126,64); use=PulseCore.Preorder.fst(126,22-126,64)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_8d384c1f201d4e3900b33303cc801bc8.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8d384c1f201d4e3900b33303cc801bc8 @u1)))
    :qid PulseCore.Preorder_interpretation_Tm_arrow_8d384c1f201d4e3900b33303cc801bc8))
  :named PulseCore.Preorder_interpretation_Tm_arrow_8d384c1f201d4e3900b33303cc801bc8))
; interpretation_Tm_arrow_bba605a74b44ed1489e475ecb5b72988
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(126,56-126,64); use=PulseCore.Preorder.fst(126,56-126,64)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_bba605a74b44ed1489e475ecb5b72988 @u1 @x2 @x3))
     (and
      ;; def=PulseCore.Preorder.fst(126,56-126,64); use=PulseCore.Preorder.fst(126,56-126,64)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (PulseCore.Preorder.hist @u1 @x2 @x3))
          (HasType @x5 (PulseCore.Preorder.hist @u1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_bba605a74b44ed1489e475ecb5b72988.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Preorder.fst(126,56-126,64); use=PulseCore.Preorder.fst(126,56-126,64)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (PulseCore.Preorder.hist @u1 @x2 @x3)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_bba605a74b44ed1489e475ecb5b72988.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_bba605a74b44ed1489e475ecb5b72988 @u1 @x2 @x3)))
    :qid PulseCore.Preorder_interpretation_Tm_arrow_bba605a74b44ed1489e475ecb5b72988))
  :named PulseCore.Preorder_interpretation_Tm_arrow_bba605a74b44ed1489e475ecb5b72988))
; interpretation_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(130,14-130,89); use=PulseCore.Preorder.fst(130,14-130,89)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fd48b904c968fa832ef16b8201dd2eff @u1))
     (and
      ;; def=PulseCore.Preorder.fst(130,14-130,89); use=PulseCore.Preorder.fst(130,14-130,89)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
          (HasType @x4 (PulseCore.Preorder.hist @u1 @x2 @x3))
          (HasType @x5 (Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1 @u1 @x2 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)
          (PulseCore.Preorder.hist @u1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Preorder.fst(130,14-130,89); use=PulseCore.Preorder.fst(130,14-130,89)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff.2))
      ;; def=PulseCore.Preorder.fst(130,14-130,89); use=PulseCore.Preorder.fst(130,14-130,89)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Preorder.preorder @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff.3))
      ;; def=PulseCore.Preorder.fst(130,14-130,89); use=PulseCore.Preorder.fst(130,14-130,89)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
          (HasType @x4 (PulseCore.Preorder.hist @u1 @x2 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fd48b904c968fa832ef16b8201dd2eff @u1)))
    :qid PulseCore.Preorder_interpretation_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff))
  :named PulseCore.Preorder_interpretation_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff))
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
; Equation for FStar.Preorder.preorder_rel
;;; Fact-ids: Name FStar.Preorder.preorder_rel; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(30,4-30,16); use=FStar.Preorder.fst(30,4-30,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Preorder.preorder_rel @u0 @x1 @x2)
     (Prims.l_and (FStar.Preorder.reflexive @u0 @x1 @x2) (FStar.Preorder.transitive @u0 @x1 @x2)))
    :pattern ((FStar.Preorder.preorder_rel @u0 @x1 @x2))
    :qid defn_equation_FStar.Preorder.preorder_rel))
  :named defn_equation_FStar.Preorder.preorder_rel))
; Equation for FStar.Preorder.reflexive
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(24,4-24,13); use=FStar.Preorder.fst(24,4-24,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Preorder.reflexive @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2)))
    :pattern ((FStar.Preorder.reflexive @u0 @x1 @x2))
    :qid defn_equation_FStar.Preorder.reflexive))
  :named defn_equation_FStar.Preorder.reflexive))
; Equation for FStar.Preorder.transitive
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(27,4-27,14); use=FStar.Preorder.fst(27,4-27,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Preorder.transitive @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u0 @x2)))
    :pattern ((FStar.Preorder.transitive @u0 @x1 @x2))
    :qid defn_equation_FStar.Preorder.transitive))
  :named defn_equation_FStar.Preorder.transitive))
; Equation for Pulse.Lib.MonotonicGhostRef.pts_to_pred
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.pts_to_pred; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-16,15); use=Pulse.Lib.MonotonicGhostRef.fst(16,4-16,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.MonotonicGhostRef.pts_to_pred @u0 @x1 @x2 @x3 @x4 @x5)
     (Prims.l_and
      (Prims.l_and
       (FStar.Real.op_Less_Equals_Dot @x3 (BoxReal 1.0))
       (Prims.b2t (Prims.uu___is_Cons @u0 @x1 @x5)))
      (Prims.eq2 @u0 @x1 (PulseCore.Preorder.curval @u0 @x1 @x2 @x5) @x4)))
    :pattern ((Pulse.Lib.MonotonicGhostRef.pts_to_pred @u0 @x1 @x2 @x3 @x4 @x5))
    :qid defn_equation_Pulse.Lib.MonotonicGhostRef.pts_to_pred))
  :named defn_equation_Pulse.Lib.MonotonicGhostRef.pts_to_pred))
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
;;; Fact-ids: Name Prims.uu___is_Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Cons @u0 @x1 @x2) (BoxBool (is-Prims.Cons @x2)))
    :pattern ((Prims.uu___is_Cons @u0 @x1 @x2))
    :qid disc_equation_Prims.Cons))
  :named disc_equation_Prims.Cons))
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
; Equation for FStar.Preorder.preorder
;;; Fact-ids: Name FStar.Preorder.preorder; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(33,5-33,13); use=FStar.Preorder.fst(33,5-33,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Preorder.preorder @u0 @x1) (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u0 @x1))
    :pattern ((FStar.Preorder.preorder @u0 @x1))
    :qid equation_FStar.Preorder.preorder))
  :named equation_FStar.Preorder.preorder))
; Equation for FStar.Preorder.preorder_rel
;;; Fact-ids: Name FStar.Preorder.preorder_rel; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(30,4-30,16); use=FStar.Preorder.fst(30,4-30,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.Preorder.preorder_rel @u0 @x1 @x2))
     ;; def=FStar.Preorder.fst(31,2-31,33); use=FStar.Preorder.fst(31,2-31,33)
     (and
      ;; def=FStar.Preorder.fst(31,2-31,15); use=FStar.Preorder.fst(31,2-31,15)
      (Valid
       ;; def=FStar.Preorder.fst(31,2-31,15); use=FStar.Preorder.fst(31,2-31,15)
       (FStar.Preorder.reflexive @u0 @x1 @x2))
      ;; def=FStar.Preorder.fst(31,19-31,33); use=FStar.Preorder.fst(31,19-31,33)
      (Valid
       ;; def=FStar.Preorder.fst(31,19-31,33); use=FStar.Preorder.fst(31,19-31,33)
       (FStar.Preorder.transitive @u0 @x1 @x2))))
    :pattern ((FStar.Preorder.preorder_rel @u0 @x1 @x2))
    :qid equation_FStar.Preorder.preorder_rel))
  :named equation_FStar.Preorder.preorder_rel))
; Equation for FStar.Preorder.reflexive
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(24,4-24,13); use=FStar.Preorder.fst(24,4-24,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.Preorder.reflexive @u0 @x1 @x2))
     ;; def=FStar.Preorder.fst(25,2-25,23); use=FStar.Preorder.fst(25,2-25,23)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.Preorder.fst(25,16-25,23); use=FStar.Preorder.fst(25,16-25,23)
        (Valid
         ;; def=FStar.Preorder.fst(25,16-25,23); use=FStar.Preorder.fst(25,16-25,23)
         (ApplyTT (ApplyTT @x2 @x3) @x3)))
       :qid equation_FStar.Preorder.reflexive.1)))
    :pattern ((FStar.Preorder.reflexive @u0 @x1 @x2))
    :qid equation_FStar.Preorder.reflexive))
  :named equation_FStar.Preorder.reflexive))
; Equation for FStar.Preorder.relation
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,5-20,13); use=FStar.Preorder.fst(20,5-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Preorder.relation @u0 @x1) (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
    :pattern ((FStar.Preorder.relation @u0 @x1))
    :qid equation_FStar.Preorder.relation))
  :named equation_FStar.Preorder.relation))
; Equation for FStar.Preorder.transitive
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(27,4-27,14); use=FStar.Preorder.fst(27,4-27,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.Preorder.transitive @u0 @x1 @x2))
     ;; def=FStar.Preorder.fst(28,2-28,60); use=FStar.Preorder.fst(28,2-28,60)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x3 @x1)
         (HasType @x4 @x1)
         (HasType @x5 @x1)
         ;; def=FStar.Preorder.fst(28,29-28,36); use=FStar.Preorder.fst(28,29-28,36)
         (Valid
          ;; def=FStar.Preorder.fst(28,29-28,36); use=FStar.Preorder.fst(28,29-28,36)
          (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.Preorder.fst(28,40-28,47); use=FStar.Preorder.fst(28,40-28,47)
         (Valid
          ;; def=FStar.Preorder.fst(28,40-28,47); use=FStar.Preorder.fst(28,40-28,47)
          (ApplyTT (ApplyTT @x2 @x4) @x5)))
        ;; def=FStar.Preorder.fst(28,53-28,60); use=FStar.Preorder.fst(28,53-28,60)
        (Valid
         ;; def=FStar.Preorder.fst(28,53-28,60); use=FStar.Preorder.fst(28,53-28,60)
         (ApplyTT (ApplyTT @x2 @x3) @x5)))
       :qid equation_FStar.Preorder.transitive.1)))
    :pattern ((FStar.Preorder.transitive @u0 @x1 @x2))
    :qid equation_FStar.Preorder.transitive))
  :named equation_FStar.Preorder.transitive))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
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
; Equation for Pulse.Lib.MonotonicGhostRef.mref
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.mref; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(10,4-10,8); use=Pulse.Lib.MonotonicGhostRef.fst(10,4-10,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1)
     (Pulse.Lib.GhostPCMReference.gref
      U_zero
      (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)))
    :pattern ((Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
    :qid equation_Pulse.Lib.MonotonicGhostRef.mref))
  :named equation_Pulse.Lib.MonotonicGhostRef.mref))
; Equation for Pulse.Lib.MonotonicGhostRef.pts_to_pred
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.pts_to_pred; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-16,15); use=Pulse.Lib.MonotonicGhostRef.fst(16,4-16,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (Pulse.Lib.MonotonicGhostRef.pts_to_pred @u0 @x1 @x2 @x3 @x4 @x5))
     ;; def=Pulse.Lib.MonotonicGhostRef.fst(22,4-22,63); use=Pulse.Lib.MonotonicGhostRef.fst(22,4-22,63)
     (and
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(22,5-22,15); use=Pulse.Lib.MonotonicGhostRef.fst(22,5-22,15)
      (Valid
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(22,5-22,15); use=Pulse.Lib.MonotonicGhostRef.fst(22,5-22,15)
       (FStar.Real.op_Less_Equals_Dot @x3 (BoxReal 1.0)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(22,19-22,26); use=Pulse.Lib.MonotonicGhostRef.fst(22,19-22,26)
      (BoxBool_proj_0 (Prims.uu___is_Cons @u0 @x1 @x5))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(22,30-22,62); use=Pulse.Lib.MonotonicGhostRef.fst(22,30-22,62)
      (= (PulseCore.Preorder.curval @u0 @x1 @x2 @x5) @x4)))
    :pattern ((Pulse.Lib.MonotonicGhostRef.pts_to_pred @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_Pulse.Lib.MonotonicGhostRef.pts_to_pred))
  :named equation_Pulse.Lib.MonotonicGhostRef.pts_to_pred))
; Equation for Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(61,4-61,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(61,4-61,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l @u0 @x1 @x2)
     (Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734 @u0 @x1 @x2))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l @u0 @x1 @x2))
    :qid equation_Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l))
  :named equation_Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l))
; Equation for Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(64,4-64,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(64,4-64,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r @u0 @x1 @x2)
     (Tm_abs_b402a0755c8a9078b07ea118441825c6 @u0 @x1 @x2))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r @u0 @x1 @x2))
    :qid equation_Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r))
  :named equation_Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r))
; Equation for Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(57,4-57,22); use=Pulse.Lib.PCM.FractionalPreorder.fst(57,4-57,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative @u0 @x1 @x2)
     (Tm_abs_c21cc9bf50cd4a59ab6919d038a55184 @u0 @x1 @x2))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative @u0 @x1 @x2))
    :qid equation_Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative))
  :named equation_Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative))
; Equation for Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(75,4-75,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(75,4-75,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit @u0 @x1 @x2)
     (Tm_abs_6f2c9ea719ecf88d2ce384efd59f3d20 @u0 @x1 @x2))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit @u0 @x1 @x2))
    :qid equation_Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit))
  :named equation_Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit))
; Equation for Pulse.Lib.PCM.FractionalPreorder.fp_pcm
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_pcm; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(81,4-81,10); use=Pulse.Lib.PCM.FractionalPreorder.fst(81,4-81,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.fp_pcm @u0 @x1 @x2)
     (FStar.PCM.Mkpcm
      @u0
      (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2)
      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u0 @x1 @x2)
      (Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative @u0 @x1 @x2)
      (Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l @u0 @x1 @x2)
      (Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r @u0 @x1 @x2)
      (Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit @u0 @x1 @x2)
      (Tm_abs_4d7461c84c1410d28d3e23e60453127f @u0 @x1 @x2)))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_pcm @u0 @x1 @x2))
    :qid equation_Pulse.Lib.PCM.FractionalPreorder.fp_pcm))
  :named equation_Pulse.Lib.PCM.FractionalPreorder.fp_pcm))
; Equation for Pulse.Lib.PCM.FractionalPreorder.fp_pcm'
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_pcm'; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(51,4-51,11); use=Pulse.Lib.PCM.FractionalPreorder.fst(51,4-51,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u0 @x1 @x2)
     (FStar.PCM.Mkpcm_
      @u0
      (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2)
      (Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2)
      (ApplyTT (ApplyTT (Pulse.Lib.PCM.FractionalPreorder.pcm_op@tok @u0) @x1) @x2)
      (Pulse.Lib.PCM.FractionalPreorder.pcm_one @u0 @x1 @x2)))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u0 @x1 @x2))
    :qid equation_Pulse.Lib.PCM.FractionalPreorder.fp_pcm_))
  :named equation_Pulse.Lib.PCM.FractionalPreorder.fp_pcm_))
; Equation for Pulse.Lib.PCM.FractionalPreorder.pcm_carrier
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_carrier; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(26,5-26,16); use=Pulse.Lib.PCM.FractionalPreorder.fst(26,5-26,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2)
     (FStar.Pervasives.Native.tuple2
      U_zero
      @u0
      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
      (PulseCore.Preorder.hist @u0 @x1 @x2)))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2))
    :qid equation_Pulse.Lib.PCM.FractionalPreorder.pcm_carrier))
  :named equation_Pulse.Lib.PCM.FractionalPreorder.pcm_carrier))
; Equation for Pulse.Lib.PCM.FractionalPreorder.pcm_composable
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,4-28,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,4-28,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2)
     (Tm_abs_c1c338e0740cd918cd4bf02eb9236389 @u0 @x1 @x2))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2))
    :qid equation_Pulse.Lib.PCM.FractionalPreorder.pcm_composable))
  :named equation_Pulse.Lib.PCM.FractionalPreorder.pcm_composable))
; Equation for Pulse.Lib.PCM.FractionalPreorder.pcm_one
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_one; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(49,4-49,11); use=Pulse.Lib.PCM.FractionalPreorder.fst(49,4-49,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.pcm_one @u0 @x1 @x2)
     (FStar.Pervasives.Native.Mktuple2
      U_zero
      @u0
      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
      (PulseCore.Preorder.hist @u0 @x1 @x2)
      (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
      (Prims.Nil @u0 @x1)))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_one @u0 @x1 @x2))
    :qid equation_Pulse.Lib.PCM.FractionalPreorder.pcm_one))
  :named equation_Pulse.Lib.PCM.FractionalPreorder.pcm_one))
; Equation for Pulse.Lib.PCM.FractionalPreorder.pcm_op
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_op; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,4-38,10); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,4-38,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.pcm_op @u0 @x1 @x2 @x3 @x4)
     (let
       ((@lb5
         (FStar.Pervasives.Native.Mktuple2
          @u0
          @u0
          (FStar.Pervasives.Native.tuple2
           U_zero
           @u0
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist @u0 @x1 @x2))
          (FStar.Pervasives.Native.tuple2
           U_zero
           @u0
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist @u0 @x1 @x2))
          @x3
          @x4)))
      (ite
       (and
        (is-FStar.Pervasives.Native.None
         (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
        (is-FStar.Pervasives.Native.None
         (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
       (FStar.Pervasives.Native.Mktuple2
        U_zero
        @u0
        (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
        (PulseCore.Preorder.hist @u0 @x1 @x2)
        (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
        (PulseCore.Preorder.p_op
         @u0
         @x1
         @x2
         (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
         (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
       (ite
        (and
         (is-FStar.Pervasives.Native.Some
          (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
         (is-FStar.Pervasives.Native.None
          (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
        @x3
        (ite
         (and
          (is-FStar.Pervasives.Native.None
           (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
          (is-FStar.Pervasives.Native.Some
           (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
         @x4
         (ite
          (and
           (is-FStar.Pervasives.Native.Some
            (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
           (is-FStar.Pervasives.Native.Some
            (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           @u0
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist @u0 @x1 @x2)
           (FStar.Pervasives.Native.Some
            U_zero
            PulseCore.FractionalPermission.perm
            (FStar.Real.op_Plus_Dot
             (FStar.Pervasives.Native.Some_@v
              (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
             (FStar.Pervasives.Native.Some_@v
              (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))))
           (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
          Tm_unit))))))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_op @u0 @x1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.PCM.FractionalPreorder.pcm_op))
  :named equation_Pulse.Lib.PCM.FractionalPreorder.pcm_op))
; Equation for PulseCore.FractionalPermission.perm
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (= PulseCore.FractionalPermission.perm Tm_refine_588475a4f32aab63f8300c00cddd4868)
  :named equation_PulseCore.FractionalPermission.perm))
; Equation for PulseCore.Preorder.curval
;;; Fact-ids: Name PulseCore.Preorder.curval; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(220,4-220,10); use=PulseCore.Preorder.fst(220,4-220,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (PulseCore.Preorder.curval @u0 @x1 @x2 @x3) (Prims.__proj__Cons__item__hd @u0 @x1 @x3))
    :pattern ((PulseCore.Preorder.curval @u0 @x1 @x2 @x3))
    :qid equation_PulseCore.Preorder.curval))
  :named equation_PulseCore.Preorder.curval))
; Equation for PulseCore.Preorder.extends
;;; Fact-ids: Name PulseCore.Preorder.extends; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(110,4-110,11); use=PulseCore.Preorder.fst(110,4-110,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends_@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid equation_PulseCore.Preorder.extends))
  :named equation_PulseCore.Preorder.extends))
; Equation for PulseCore.Preorder.hist
;;; Fact-ids: Name PulseCore.Preorder.hist; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(94,4-94,8); use=PulseCore.Preorder.fst(94,4-94,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.hist @u0 @x1 @x2)
     (Tm_refine_f001a15dbb3398df80eb881866d70917 @u0 @x1 @x2))
    :pattern ((PulseCore.Preorder.hist @u0 @x1 @x2))
    :qid equation_PulseCore.Preorder.hist))
  :named equation_PulseCore.Preorder.hist))
; Equation for PulseCore.Preorder.p_composable
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(126,4-126,16); use=PulseCore.Preorder.fst(126,4-126,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.p_composable @u0 @x1 @x2)
     (Tm_abs_5fa10f0f276cff829eebea92291b7a59 @u0 @x1 @x2))
    :pattern ((PulseCore.Preorder.p_composable @u0 @x1 @x2))
    :qid equation_PulseCore.Preorder.p_composable))
  :named equation_PulseCore.Preorder.p_composable))
; Equation for PulseCore.Preorder.p_op
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(130,4-130,8); use=PulseCore.Preorder.fst(130,4-130,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4)
     (let
       ((@lb5
         (Prims.op_GreaterThanOrEqual
          (FStar.List.Tot.Base.length @u0 @x1 @x3)
          (FStar.List.Tot.Base.length @u0 @x1 @x4))))
      (ite
       (= @lb5 (BoxBool true))
       @x3
       (let
         ((@lb6
           (Prims.op_Equality
            Prims.nat
            (FStar.List.Tot.Base.length @u0 @x1 @x3)
            (FStar.List.Tot.Base.length @u0 @x1 @x4))))
        (ite (= @lb6 (BoxBool true)) @x3 @x4)))))
    :pattern ((PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4))
    :qid equation_PulseCore.Preorder.p_op))
  :named equation_PulseCore.Preorder.p_op))
; Equation for PulseCore.Preorder.vhist
;;; Fact-ids: Name PulseCore.Preorder.vhist; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(217,4-217,9); use=PulseCore.Preorder.fst(217,4-217,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.vhist @u0 @x1 @x2)
     (Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7 @u0 @x1 @x2))
    :pattern ((PulseCore.Preorder.vhist @u0 @x1 @x2))
    :qid equation_PulseCore.Preorder.vhist))
  :named equation_PulseCore.Preorder.vhist))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.length
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Prims.Nil @lb4)
        (BoxInt 0)
        (ite
         (is-Prims.Cons @lb4)
         (Prims.op_Addition
          (BoxInt 1)
          (FStar.List.Tot.Base.length.fuel_instrumented @u0 @u1 @x2 (Prims.Cons_@tl @lb4)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid equation_with_fuel_FStar.List.Tot.Base.length.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.length.fuel_instrumented))
; Equation for fuel-instrumented recursive function: PulseCore.Preorder.extends'
;;; Fact-ids: Name PulseCore.Preorder.extends'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(97,8-97,16); use=PulseCore.Preorder.fst(97,8-97,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
      (HasType @x4 (PulseCore.Preorder.hist @u1 @x2 @x3))
      (HasType @x5 (PulseCore.Preorder.hist @u1 @x2 @x3)))
     (=
      (PulseCore.Preorder.extends_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
      (Prims.l_or
       (Prims.eq2 @u1 (PulseCore.Preorder.hist @u1 @x2 @x3) @x4 @x5)
       (Prims.l_and
        (Prims.b2t (Prims.uu___is_Cons @u1 @x2 @x4))
        (PulseCore.Preorder.extends_.fuel_instrumented
         @u0
         @u1
         @x2
         @x3
         (Prims.__proj__Cons__item__tl @u1 @x2 @x4)
         @x5)))))
    :weight 0
    :pattern ((PulseCore.Preorder.extends_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid equation_with_fuel_PulseCore.Preorder.extends_.fuel_instrumented))
  :named equation_with_fuel_PulseCore.Preorder.extends_.fuel_instrumented))
; Equation for fuel-instrumented recursive function: PulseCore.Preorder.qhistory
;;; Fact-ids: Name PulseCore.Preorder.qhistory; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(87,8-87,16); use=PulseCore.Preorder.fst(87,8-87,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (PulseCore.Preorder.qhistory.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x4))
       (ite
        (is-Prims.Nil @lb5)
        Prims.l_True
        (ite
         (and (is-Prims.Cons @lb5) (is-Prims.Nil (Prims.Cons_@tl @lb5)))
         Prims.l_True
         (ite
          (and (is-Prims.Cons @lb5) (is-Prims.Cons (Prims.Cons_@tl @lb5)))
          (Prims.l_and
           (ApplyTT (ApplyTT @x3 (Prims.Cons_@hd (Prims.Cons_@tl @lb5))) (Prims.Cons_@hd @lb5))
           (PulseCore.Preorder.qhistory.fuel_instrumented
            @u0
            @u1
            @x2
            @x3
            (Prims.Cons
             @u1
             @x2
             (Prims.Cons_@hd (Prims.Cons_@tl @lb5))
             (Prims.Cons_@tl (Prims.Cons_@tl @lb5)))))
          Tm_unit))))))
    :weight 0
    :pattern ((PulseCore.Preorder.qhistory.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_PulseCore.Preorder.qhistory.fuel_instrumented))
  :named equation_with_fuel_PulseCore.Preorder.qhistory.fuel_instrumented))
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
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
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
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,4-28,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,4-28,18)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.PCM.FractionalPreorder.pcm_composable@tok @u0)
     (Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5 @u0))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_composable@tok @u0))
    :qid function_token_typing_Pulse.Lib.PCM.FractionalPreorder.pcm_composable))
  :named function_token_typing_Pulse.Lib.PCM.FractionalPreorder.pcm_composable))
; function token typing
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_op; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,4-38,10); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,4-38,10)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.PCM.FractionalPreorder.pcm_op@tok @u0)
     (Tm_arrow_a156be3f8e19cf57bf16fc6fba703653 @u0))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_op@tok @u0))
    :qid function_token_typing_Pulse.Lib.PCM.FractionalPreorder.pcm_op))
  :named function_token_typing_Pulse.Lib.PCM.FractionalPreorder.pcm_op))
; function token typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named function_token_typing_PulseCore.FractionalPermission.perm))
; function token typing
;;; Fact-ids: Name PulseCore.Preorder.extends; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(110,4-110,11); use=PulseCore.Preorder.fst(110,4-110,11)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Preorder.extends@tok @u0) (Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172 @u0))
    :pattern ((PulseCore.Preorder.extends@tok @u0))
    :qid function_token_typing_PulseCore.Preorder.extends))
  :named function_token_typing_PulseCore.Preorder.extends))
; function token typing
;;; Fact-ids: Name PulseCore.Preorder.extends'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(97,8-97,16); use=PulseCore.Preorder.fst(97,8-97,16)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Preorder.extends_@tok @u0) (Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43 @u0))
    :pattern ((PulseCore.Preorder.extends_@tok @u0))
    :qid function_token_typing_PulseCore.Preorder.extends_))
  :named function_token_typing_PulseCore.Preorder.extends_))
; function token typing
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(126,4-126,16); use=PulseCore.Preorder.fst(126,4-126,16)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.Preorder.p_composable@tok @u0)
     (Tm_arrow_8d384c1f201d4e3900b33303cc801bc8 @u0))
    :pattern ((PulseCore.Preorder.p_composable@tok @u0))
    :qid function_token_typing_PulseCore.Preorder.p_composable))
  :named function_token_typing_PulseCore.Preorder.p_composable))
; function token typing
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(130,4-130,8); use=PulseCore.Preorder.fst(130,4-130,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Preorder.p_op@tok @u0) (Tm_arrow_fd48b904c968fa832ef16b8201dd2eff @u0))
    :pattern ((PulseCore.Preorder.p_op@tok @u0))
    :qid function_token_typing_PulseCore.Preorder.p_op))
  :named function_token_typing_PulseCore.Preorder.p_op))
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
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_588475a4f32aab63f8300c00cddd4868
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_588475a4f32aab63f8300c00cddd4868))
   (Valid (Prims.hasEq U_zero FStar.Real.real)))
  :named haseqTm_refine_588475a4f32aab63f8300c00cddd4868))
; haseq for Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(130,50-130,80); use=PulseCore.Preorder.fst(130,50-130,80)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (PulseCore.Preorder.hist @u0 @x1 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_95c018dbf2a934ae24ad8c45f939a0e1))
  :named haseqTm_refine_95c018dbf2a934ae24ad8c45f939a0e1))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7
;;; Fact-ids: Name PulseCore.Preorder.vhist; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(217,42-217,59); use=PulseCore.Preorder.fst(217,42-217,59)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (PulseCore.Preorder.hist @u0 @x1 @x2))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7 @u0 @x1 @x2))))
    :qid haseqTm_refine_b0b2997d708899e152da1dc8e2b3e7d7))
  :named haseqTm_refine_b0b2997d708899e152da1dc8e2b3e7d7))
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
; haseq for Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_op; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(40,2-40,44); use=Pulse.Lib.PCM.FractionalPreorder.fst(40,2-40,44)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b9ae8b851b90ee40a45e94e0e2c05f18))
  :named haseqTm_refine_b9ae8b851b90ee40a45e94e0e2c05f18))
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
; haseq for Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a
;;; Fact-ids: Name FStar.Preorder.preorder; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(33,25-33,57); use=FStar.Preorder.fst(33,25-33,57)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Preorder.relation @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u0 @x1))))
    :qid haseqTm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
  :named haseqTm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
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
; haseq for Tm_refine_f001a15dbb3398df80eb881866d70917
;;; Fact-ids: Name PulseCore.Preorder.hist; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(94,41-94,63); use=PulseCore.Preorder.fst(94,41-94,63)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f001a15dbb3398df80eb881866d70917 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_f001a15dbb3398df80eb881866d70917 @u0 @x1 @x2))))
    :qid haseqTm_refine_f001a15dbb3398df80eb881866d70917))
  :named haseqTm_refine_f001a15dbb3398df80eb881866d70917))
; haseq for Tm_refine_f360832bc8ab26c0c0b0547e2b675640
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1))))
    :qid haseqTm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named haseqTm_refine_f360832bc8ab26c0c0b0547e2b675640))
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
; interpretation_Tm_abs_2731b09397256d9a47374d9f82e2d034
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(25,2-25,23); use=FStar.Preorder.fst(25,2-25,23)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u2 @x3) @x0)
     (ApplyTT (ApplyTT @x3 @x0) @x0))
    :pattern ((ApplyTT (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_2731b09397256d9a47374d9f82e2d034))
  :named interpretation_Tm_abs_2731b09397256d9a47374d9f82e2d034))
; interpretation_Tm_abs_4d7461c84c1410d28d3e23e60453127f
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_pcm; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(87,21-87,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(87,21-87,25)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= (ApplyTT (Tm_abs_4d7461c84c1410d28d3e23e60453127f @u1 @x2 @x3) @x0) Prims.l_True)
    :pattern ((ApplyTT (Tm_abs_4d7461c84c1410d28d3e23e60453127f @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_4d7461c84c1410d28d3e23e60453127f))
  :named interpretation_Tm_abs_4d7461c84c1410d28d3e23e60453127f))
; interpretation_Tm_abs_5fa10f0f276cff829eebea92291b7a59
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(127,15-127,41); use=PulseCore.Preorder.fst(127,15-127,41)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_5fa10f0f276cff829eebea92291b7a59 @u2 @x3 @x4) @x0) @x1)
     (Prims.l_or
      (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u2) @x3) @x4) @x0) @x1)
      (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u2) @x3) @x4) @x1) @x0)))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_5fa10f0f276cff829eebea92291b7a59 @u2 @x3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_5fa10f0f276cff829eebea92291b7a59))
  :named interpretation_Tm_abs_5fa10f0f276cff829eebea92291b7a59))
; interpretation_Tm_abs_6f2c9ea719ecf88d2ce384efd59f3d20
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= (ApplyTT (Tm_abs_6f2c9ea719ecf88d2ce384efd59f3d20 @u1 @x2 @x3) @x0) Tm_unit)
    :pattern ((ApplyTT (Tm_abs_6f2c9ea719ecf88d2ce384efd59f3d20 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_6f2c9ea719ecf88d2ce384efd59f3d20))
  :named interpretation_Tm_abs_6f2c9ea719ecf88d2ce384efd59f3d20))
; interpretation_Tm_abs_b402a0755c8a9078b07ea118441825c6
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (Tm_abs_b402a0755c8a9078b07ea118441825c6 @u3 @x4 @x5) @x0) @x1) @x2)
     Tm_unit)
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (Tm_abs_b402a0755c8a9078b07ea118441825c6 @u3 @x4 @x5) @x0) @x1) @x2))
    :qid interpretation_Tm_abs_b402a0755c8a9078b07ea118441825c6))
  :named interpretation_Tm_abs_b402a0755c8a9078b07ea118441825c6))
; interpretation_Tm_abs_c1c338e0740cd918cd4bf02eb9236389
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(30,2-36,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(30,2-36,23)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_c1c338e0740cd918cd4bf02eb9236389 @u2 @x3 @x4) @x0) @x1)
     (let
       ((@lb5
         (FStar.Pervasives.Native.Mktuple2
          @u2
          @u2
          (FStar.Pervasives.Native.tuple2
           U_zero
           @u2
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist @u2 @x3 @x4))
          (FStar.Pervasives.Native.tuple2
           U_zero
           @u2
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist @u2 @x3 @x4))
          @x0
          @x1)))
      (ite
       (and
        (is-FStar.Pervasives.Native.None
         (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
        (is-FStar.Pervasives.Native.None
         (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
       (Prims.l_or
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u2) @x3) @x4)
          (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
         (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u2) @x3) @x4)
          (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
         (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))))
       (ite
        (and
         (is-FStar.Pervasives.Native.Some
          (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
         (is-FStar.Pervasives.Native.None
          (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u2) @x3) @x4)
          (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
         (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
        (ite
         (and
          (is-FStar.Pervasives.Native.None
           (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
          (is-FStar.Pervasives.Native.Some
           (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u2) @x3) @x4)
           (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
          (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
         (ite
          (and
           (is-FStar.Pervasives.Native.Some
            (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
           (is-FStar.Pervasives.Native.Some
            (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
          (Prims.l_and
           (Prims.eq2
            @u2
            (PulseCore.Preorder.hist @u2 @x3 @x4)
            (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
            (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
           (FStar.Real.op_Less_Equals_Dot
            (FStar.Real.op_Plus_Dot
             (FStar.Pervasives.Native.Some_@v
              (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
             (FStar.Pervasives.Native.Some_@v
              (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
            (BoxReal 1.0)))
          Tm_unit))))))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_c1c338e0740cd918cd4bf02eb9236389 @u2 @x3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_c1c338e0740cd918cd4bf02eb9236389))
  :named interpretation_Tm_abs_c1c338e0740cd918cd4bf02eb9236389))
; interpretation_Tm_abs_c21cc9bf50cd4a59ab6919d038a55184
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(58,13-58,15); use=Pulse.Lib.PCM.FractionalPreorder.fst(58,13-58,15)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (= (ApplyTT (ApplyTT (Tm_abs_c21cc9bf50cd4a59ab6919d038a55184 @u2 @x3 @x4) @x0) @x1) Tm_unit)
    :pattern ((ApplyTT (ApplyTT (Tm_abs_c21cc9bf50cd4a59ab6919d038a55184 @u2 @x3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_c21cc9bf50cd4a59ab6919d038a55184))
  :named interpretation_Tm_abs_c21cc9bf50cd4a59ab6919d038a55184))
; interpretation_Tm_abs_cafb707b7f037edb87efddab40dde2b8
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,15-28,60); use=FStar.Preorder.fst(28,15-28,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
  :named interpretation_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
; interpretation_Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734 @u3 @x4 @x5) @x0) @x1) @x2)
     Tm_unit)
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734 @u3 @x4 @x5) @x0) @x1) @x2))
    :qid interpretation_Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734))
  :named interpretation_Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734))
; interpretation_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,21-28,60); use=FStar.Preorder.fst(28,21-28,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_imp
      (Prims.l_and (ApplyTT (ApplyTT @x3 @x4) @x5) (ApplyTT (ApplyTT @x3 @x5) @x0))
      (ApplyTT (ApplyTT @x3 @x4) @x0)))
    :pattern ((ApplyTT (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
  :named interpretation_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
; interpretation_Tm_abs_e0f4762bfbd4803896d91b951f187426
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,21-28,60); use=FStar.Preorder.fst(28,21-28,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x1 @u2 @x3 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_e0f4762bfbd4803896d91b951f187426))
  :named interpretation_Tm_abs_e0f4762bfbd4803896d91b951f187426))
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
; kinding_Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172
;;; Fact-ids: Name PulseCore.Preorder.extends; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(110,17-110,62); use=PulseCore.Preorder.fst(110,17-110,62)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172))
  :named kinding_Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172))
; kinding_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43
;;; Fact-ids: Name PulseCore.Preorder.extends'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(97,22-97,61); use=PulseCore.Preorder.fst(97,22-98,26)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43))
  :named kinding_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43))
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
; kinding_Tm_arrow_8d384c1f201d4e3900b33303cc801bc8
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(126,22-126,64); use=PulseCore.Preorder.fst(126,22-126,64)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_8d384c1f201d4e3900b33303cc801bc8 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_8d384c1f201d4e3900b33303cc801bc8 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_8d384c1f201d4e3900b33303cc801bc8))
  :named kinding_Tm_arrow_8d384c1f201d4e3900b33303cc801bc8))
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
; kinding_Tm_arrow_a156be3f8e19cf57bf16fc6fba703653
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_op; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_a156be3f8e19cf57bf16fc6fba703653 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_a156be3f8e19cf57bf16fc6fba703653 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_a156be3f8e19cf57bf16fc6fba703653))
  :named kinding_Tm_arrow_a156be3f8e19cf57bf16fc6fba703653))
; kinding_Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,53-28,68); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,53-28,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83))
  :named kinding_Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83))
; kinding_Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_pcm; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(51,44-51,59); use=Pulse.Lib.PCM.FractionalPreorder.fst(82,2-87,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d))
  :named kinding_Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d))
; kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
  :named kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
; kinding_Tm_arrow_bba605a74b44ed1489e475ecb5b72988
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(126,56-126,64); use=PulseCore.Preorder.fst(126,56-126,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_bba605a74b44ed1489e475ecb5b72988 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_bba605a74b44ed1489e475ecb5b72988 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_bba605a74b44ed1489e475ecb5b72988))
  :named kinding_Tm_arrow_bba605a74b44ed1489e475ecb5b72988))
; kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275))
  :named kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275))
; kinding_Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,23-28,68); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,23-28,68)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5))
  :named kinding_Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5))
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
; kinding_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(130,14-130,89); use=PulseCore.Preorder.fst(130,14-130,89)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_fd48b904c968fa832ef16b8201dd2eff @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_fd48b904c968fa832ef16b8201dd2eff @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff))
  :named kinding_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; \/ interpretation
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (or (Valid @x0) (Valid @x1)) (Valid (Prims.l_or @x0 @x1)))
    :pattern ((Prims.l_or @x0 @x1))
    :qid l_or-interp))
  :named l_or-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,2-28,60); use=FStar.Preorder.fst(28,2-28,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u0 @x2)))
     ;; def=FStar.Preorder.fst(28,2-28,60); use=FStar.Preorder.fst(28,2-28,60)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x3 @x1)
         (HasType @x4 @x1)
         (HasType @x5 @x1)
         ;; def=FStar.Preorder.fst(28,29-28,36); use=FStar.Preorder.fst(28,29-28,36)
         (Valid
          ;; def=FStar.Preorder.fst(28,29-28,36); use=FStar.Preorder.fst(28,29-28,36)
          (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.Preorder.fst(28,40-28,47); use=FStar.Preorder.fst(28,40-28,47)
         (Valid
          ;; def=FStar.Preorder.fst(28,40-28,47); use=FStar.Preorder.fst(28,40-28,47)
          (ApplyTT (ApplyTT @x2 @x4) @x5)))
        ;; def=FStar.Preorder.fst(28,53-28,60); use=FStar.Preorder.fst(28,53-28,60)
        (Valid
         ;; def=FStar.Preorder.fst(28,53-28,60); use=FStar.Preorder.fst(28,53-28,60)
         (ApplyTT (ApplyTT @x2 @x3) @x5)))
       :qid l_quant_interp_024cbaf4b1d0dae752d50a3c76fdca93.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u0 @x2))))
    :qid l_quant_interp_024cbaf4b1d0dae752d50a3c76fdca93))
  :named l_quant_interp_024cbaf4b1d0dae752d50a3c76fdca93))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(25,2-25,23); use=FStar.Preorder.fst(25,2-25,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2)))
     ;; def=FStar.Preorder.fst(25,2-25,23); use=FStar.Preorder.fst(25,2-25,23)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.Preorder.fst(25,16-25,23); use=FStar.Preorder.fst(25,16-25,23)
        (Valid
         ;; def=FStar.Preorder.fst(25,16-25,23); use=FStar.Preorder.fst(25,16-25,23)
         (ApplyTT (ApplyTT @x2 @x3) @x3)))
       :qid l_quant_interp_41b55f66936a3669e84b87fac0d30a92.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2))))
    :qid l_quant_interp_41b55f66936a3669e84b87fac0d30a92))
  :named l_quant_interp_41b55f66936a3669e84b87fac0d30a92))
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
; Lemma: Pulse.Lib.Core.timeless_exists
;;; Fact-ids: Name Pulse.Lib.Core.timeless_exists; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0))
      ;; def=Pulse.Lib.Core.fsti(99,14-99,38); use=Pulse.Lib.Core.fsti(99,14-99,38)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         ;; def=Pulse.Lib.Core.fsti(99,24-99,38); use=Pulse.Lib.Core.fsti(99,24-99,38)
         (Valid
          ;; def=Pulse.Lib.Core.fsti(99,24-99,38); use=Pulse.Lib.Core.fsti(99,24-99,38)
          (Pulse.Lib.Core.timeless (ApplyTT @x2 @x3))))
        :qid lemma_Pulse.Lib.Core.timeless_exists.1)))
     ;; def=Pulse.Lib.Core.fsti(100,13-100,40); use=Pulse.Lib.Core.fsti(100,13-100,40)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(100,13-100,40); use=Pulse.Lib.Core.fsti(100,13-100,40)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_exists_Star @u0 @x1 @x2))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_exists_Star @u0 @x1 @x2)))
    :qid lemma_Pulse.Lib.Core.timeless_exists))
  :named lemma_Pulse.Lib.Core.timeless_exists))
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
; Lemma: PulseCore.Preorder.extends_disjunction
;;; Fact-ids: Name PulseCore.Preorder.extends_disjunction; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.hist @u0 @x1 @x2))
      (HasType @x4 (PulseCore.Preorder.hist @u0 @x1 @x2))
      (HasType @x5 (PulseCore.Preorder.hist @u0 @x1 @x2))
      ;; def=PulseCore.Preorder.fst(175,11-175,24); use=PulseCore.Preorder.fst(175,11-175,24)
      (Valid
       ;; def=PulseCore.Preorder.fst(175,11-175,24); use=PulseCore.Preorder.fst(175,11-175,24)
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2) @x5) @x3))
      ;; def=PulseCore.Preorder.fst(175,28-175,41); use=PulseCore.Preorder.fst(175,28-175,41)
      (Valid
       ;; def=PulseCore.Preorder.fst(175,28-175,41); use=PulseCore.Preorder.fst(175,28-175,41)
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2) @x5) @x4)))
     ;; def=PulseCore.Preorder.fst(175,46-175,76); use=PulseCore.Preorder.fst(175,46-175,76)
     (or
      ;; def=PulseCore.Preorder.fst(175,46-175,59); use=PulseCore.Preorder.fst(175,46-175,59)
      (Valid
       ;; def=PulseCore.Preorder.fst(175,46-175,59); use=PulseCore.Preorder.fst(175,46-175,59)
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2) @x3) @x4))
      ;; def=PulseCore.Preorder.fst(175,63-175,76); use=PulseCore.Preorder.fst(175,63-175,76)
      (Valid
       ;; def=PulseCore.Preorder.fst(175,63-175,76); use=PulseCore.Preorder.fst(175,63-175,76)
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2) @x4) @x3))))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2) @x5) @x3)
      (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2) @x5) @x4))
    :qid lemma_PulseCore.Preorder.extends_disjunction))
  :named lemma_PulseCore.Preorder.extends_disjunction))
; Lemma: PulseCore.Preorder.extends_length_eq
;;; Fact-ids: Name PulseCore.Preorder.extends_length_eq; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.hist @u0 @x1 @x2))
      (HasType @x4 (PulseCore.Preorder.hist @u0 @x1 @x2))
      ;; def=PulseCore.Preorder.fst(116,20-116,33); use=PulseCore.Preorder.fst(116,20-116,33)
      (Valid
       ;; def=PulseCore.Preorder.fst(116,20-116,33); use=PulseCore.Preorder.fst(116,20-116,33)
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2) @x3) @x4)))
     ;; def=PulseCore.Preorder.fst(116,38-116,75); use=PulseCore.Preorder.fst(116,38-116,75)
     (or
      ;; def=PulseCore.Preorder.fst(116,38-116,46); use=PulseCore.Preorder.fst(116,38-116,46)
      (= @x3 @x4)
      ;; def=PulseCore.Preorder.fst(116,50-116,75); use=PulseCore.Preorder.fst(116,50-116,75)
      (>
       (BoxInt_proj_0 (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u0 @x1 @x3))
       (BoxInt_proj_0 (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u0 @x1 @x4)))))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2) @x3) @x4))
    :qid lemma_PulseCore.Preorder.extends_length_eq))
  :named lemma_PulseCore.Preorder.extends_length_eq))
; Lemma: PulseCore.Preorder.extends_related_head
;;; Fact-ids: Name PulseCore.Preorder.extends_related_head; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.hist @u0 @x1 @x2))
      (HasType @x4 (PulseCore.Preorder.hist @u0 @x1 @x2))
      ;; def=PulseCore.Preorder.fst(186,6-186,19); use=PulseCore.Preorder.fst(186,6-186,19)
      (Valid
       ;; def=PulseCore.Preorder.fst(186,6-186,19); use=PulseCore.Preorder.fst(186,6-186,19)
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2) @x3) @x4))
      ;; def=PulseCore.Preorder.fst(187,6-187,13); use=PulseCore.Preorder.fst(187,6-187,13)
      (BoxBool_proj_0 (Prims.uu___is_Cons @u0 @x1 @x3))
      ;; def=PulseCore.Preorder.fst(188,6-188,13); use=PulseCore.Preorder.fst(188,6-188,13)
      (BoxBool_proj_0 (Prims.uu___is_Cons @u0 @x1 @x4)))
     ;; def=PulseCore.Preorder.fst(188,18-188,43); use=PulseCore.Preorder.fst(188,18-188,43)
     (Valid
      ;; def=PulseCore.Preorder.fst(188,18-188,43); use=PulseCore.Preorder.fst(188,18-188,43)
      (ApplyTT
       (ApplyTT @x2 (Prims.__proj__Cons__item__hd @u0 @x1 @x4))
       (Prims.__proj__Cons__item__hd @u0 @x1 @x3))))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2) @x3) @x4))
    :qid lemma_PulseCore.Preorder.extends_related_head))
  :named lemma_PulseCore.Preorder.extends_related_head))
; Lemma: PulseCore.Preorder.extends_trans
;;; Fact-ids: Name PulseCore.Preorder.extends_trans; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.hist @u0 @x1 @x2))
      (HasType @x4 (PulseCore.Preorder.hist @u0 @x1 @x2))
      (HasType @x5 (PulseCore.Preorder.hist @u0 @x1 @x2))
      ;; def=PulseCore.Preorder.fst(102,11-102,25); use=PulseCore.Preorder.fst(102,11-102,25)
      (Valid
       ;; def=PulseCore.Preorder.fst(102,11-102,25); use=PulseCore.Preorder.fst(102,11-102,25)
       (PulseCore.Preorder.extends_.fuel_instrumented ZFuel @u0 @x1 @x2 @x3 @x4))
      ;; def=PulseCore.Preorder.fst(102,29-102,43); use=PulseCore.Preorder.fst(102,29-102,43)
      (Valid
       ;; def=PulseCore.Preorder.fst(102,29-102,43); use=PulseCore.Preorder.fst(102,29-102,43)
       (PulseCore.Preorder.extends_.fuel_instrumented ZFuel @u0 @x1 @x2 @x4 @x5)))
     ;; def=PulseCore.Preorder.fst(102,48-102,62); use=PulseCore.Preorder.fst(102,48-102,62)
     (Valid
      ;; def=PulseCore.Preorder.fst(102,48-102,62); use=PulseCore.Preorder.fst(102,48-102,62)
      (PulseCore.Preorder.extends_.fuel_instrumented ZFuel @u0 @x1 @x2 @x3 @x5)))
    :pattern
     ((PulseCore.Preorder.extends_.fuel_instrumented ZFuel @u0 @x1 @x2 @x3 @x4)
      (PulseCore.Preorder.extends_.fuel_instrumented ZFuel @u0 @x1 @x2 @x4 @x5))
    :qid lemma_PulseCore.Preorder.extends_trans))
  :named lemma_PulseCore.Preorder.extends_trans))
; Lemma: PulseCore.Preorder.p_op_extends
;;; Fact-ids: Name PulseCore.Preorder.p_op_extends; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.hist @u0 @x1 @x2))
      (HasType @x4 (Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1 @u0 @x1 @x2 @x3)))
     ;; def=PulseCore.Preorder.fst(139,19-141,57); use=PulseCore.Preorder.fst(139,19-141,57)
     (and
      ;; def=PulseCore.Preorder.fst(139,20-139,42); use=PulseCore.Preorder.fst(139,20-139,42)
      (Valid
       ;; def=PulseCore.Preorder.fst(139,20-139,42); use=PulseCore.Preorder.fst(139,20-139,42)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2)
         (PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4))
        @x3))
      ;; def=PulseCore.Preorder.fst(140,20-140,42); use=PulseCore.Preorder.fst(140,20-140,42)
      (Valid
       ;; def=PulseCore.Preorder.fst(140,20-140,42); use=PulseCore.Preorder.fst(140,20-140,42)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2)
         (PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4))
        @x4))
      ;; def=PulseCore.Preorder.fst(141,20-141,56); use=PulseCore.Preorder.fst(141,20-141,56)
      (or
       ;; def=PulseCore.Preorder.fst(141,21-141,36); use=PulseCore.Preorder.fst(141,21-141,36)
       (= (PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4) @x3)
       ;; def=PulseCore.Preorder.fst(141,40-141,55); use=PulseCore.Preorder.fst(141,40-141,55)
       (= (PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4) @x4))))
    :pattern ((PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4))
    :qid lemma_PulseCore.Preorder.p_op_extends))
  :named lemma_PulseCore.Preorder.p_op_extends))
; Lemma: PulseCore.Preorder.p_op_nil
;;; Fact-ids: Name PulseCore.Preorder.p_op_nil; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.hist @u0 @x1 @x2)))
     ;; def=PulseCore.Preorder.fst(148,19-148,60); use=PulseCore.Preorder.fst(148,19-148,60)
     (and
      ;; def=PulseCore.Preorder.fst(148,20-148,39); use=PulseCore.Preorder.fst(148,20-148,39)
      (Valid
       ;; def=PulseCore.Preorder.fst(148,20-148,39); use=PulseCore.Preorder.fst(148,20-148,39)
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2) @x3)
        (Prims.Nil @u0 @x1)))
      ;; def=PulseCore.Preorder.fst(148,43-148,59); use=PulseCore.Preorder.fst(148,43-148,59)
      (= (PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 (Prims.Nil @u0 @x1)) @x3)))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2) @x3)
       (Prims.Nil @u0 @x1)))
    :qid lemma_PulseCore.Preorder.p_op_nil))
  :named lemma_PulseCore.Preorder.p_op_nil))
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
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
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
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,11-578,13); use=Prims.fst(578,11-578,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.__proj__Cons__item__hd @u0 @x1 @x2) (Prims.Cons_@hd @x2))
    :pattern ((Prims.__proj__Cons__item__hd @u0 @x1 @x2))
    :qid proj_equation_Prims.Cons_@hd))
  :named proj_equation_Prims.Cons_@hd))
; Projector equation
;;; Fact-ids: Name Prims.__proj__Cons__item__tl; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,20-578,22); use=Prims.fst(578,20-578,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.__proj__Cons__item__tl @u0 @x1 @x2) (Prims.Cons_@tl @x2))
    :pattern ((Prims.__proj__Cons__item__tl @u0 @x1 @x2))
    :qid proj_equation_Prims.Cons_@tl))
  :named proj_equation_Prims.Cons_@tl))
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
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(130,50-130,80); use=PulseCore.Preorder.fst(130,50-130,80)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Preorder.hist @u2 @x3 @x4))
      ;; def=PulseCore.Preorder.fst(130,60-130,78); use=PulseCore.Preorder.fst(130,60-130,78)
      (Valid
       ;; def=PulseCore.Preorder.fst(130,60-130,78); use=PulseCore.Preorder.fst(130,60-130,78)
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u2) @x3) @x4) @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1))
  :named refinement_interpretation_Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1))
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
;;; Fact-ids: Name PulseCore.Preorder.vhist; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(217,42-217,59); use=PulseCore.Preorder.fst(217,42-217,59)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Preorder.hist @u2 @x3 @x4))
      ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(217,51-217,58)
      (BoxBool_proj_0 (Prims.uu___is_Cons @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7))
  :named refinement_interpretation_Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7))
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
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_op; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(40,2-40,44); use=Pulse.Lib.PCM.FractionalPreorder.fst(40,2-40,44)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u2 @x3 @x4))
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(40,21-40,41); use=Pulse.Lib.PCM.FractionalPreorder.fst(40,21-40,41)
      (Valid
       ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(40,21-40,41); use=Pulse.Lib.PCM.FractionalPreorder.fst(40,21-40,41)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (Pulse.Lib.PCM.FractionalPreorder.pcm_composable@tok @u2) @x3) @x4)
         @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18))
  :named refinement_interpretation_Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18))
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
;;; Fact-ids: Name FStar.Preorder.preorder; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(33,25-33,57); use=FStar.Preorder.fst(33,25-33,57)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Preorder.relation @u2 @x3))
      ;; def=FStar.Preorder.fst(33,40-33,56); use=FStar.Preorder.fst(33,40-33,56)
      (Valid
       ;; def=FStar.Preorder.fst(33,40-33,56); use=FStar.Preorder.fst(33,40-33,56)
       (FStar.Preorder.preorder_rel @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
  :named refinement_interpretation_Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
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
;;; Fact-ids: Name PulseCore.Preorder.hist; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(94,41-94,63); use=PulseCore.Preorder.fst(94,41-94,63)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f001a15dbb3398df80eb881866d70917 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
      (Valid
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
       (PulseCore.Preorder.qhistory @u2 @x3 @x4 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f001a15dbb3398df80eb881866d70917 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_f001a15dbb3398df80eb881866d70917))
  :named refinement_interpretation_Tm_refine_f001a15dbb3398df80eb881866d70917))
; refinement_interpretation
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
      (BoxBool_proj_0 (Prims.uu___is_Cons @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named refinement_interpretation_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType Tm_refine_588475a4f32aab63f8300c00cddd4868 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_588475a4f32aab63f8300c00cddd4868))
; refinement kinding
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(130,50-130,80); use=PulseCore.Preorder.fst(130,50-130,80)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1))
  :named refinement_kinding_Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name PulseCore.Preorder.vhist; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(217,42-217,59); use=PulseCore.Preorder.fst(217,42-217,59)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7))
  :named refinement_kinding_Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7))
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
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_op; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(40,2-40,44); use=Pulse.Lib.PCM.FractionalPreorder.fst(40,2-40,44)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18))
  :named refinement_kinding_Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18))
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
;;; Fact-ids: Name FStar.Preorder.preorder; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(33,25-33,57); use=FStar.Preorder.fst(33,25-33,57)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
  :named refinement_kinding_Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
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
;;; Fact-ids: Name PulseCore.Preorder.hist; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(94,41-94,63); use=PulseCore.Preorder.fst(94,41-94,63)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_f001a15dbb3398df80eb881866d70917 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f001a15dbb3398df80eb881866d70917 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f001a15dbb3398df80eb881866d70917))
  :named refinement_kinding_Tm_refine_f001a15dbb3398df80eb881866d70917))
; refinement kinding
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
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
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
     (HasType (FStar.List.Tot.Base.length.fuel_instrumented @u0 @u1 @x2 @x3) Prims.nat))
    :pattern ((FStar.List.Tot.Base.length.fuel_instrumented @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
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
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,4-28,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,4-28,18)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,4-28,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,4-28,18)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (Pulse.Lib.PCM.FractionalPreorder.pcm_composable@tok @u0) @x1) @x2)
       (Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2))
      :pattern
       ((ApplyTT (ApplyTT (Pulse.Lib.PCM.FractionalPreorder.pcm_composable@tok @u0) @x1) @x2))
      :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2))
      :qid token_correspondence_Pulse.Lib.PCM.FractionalPreorder.pcm_composable.1))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_composable@tok @u0))
    :qid token_correspondence_Pulse.Lib.PCM.FractionalPreorder.pcm_composable))
  :named token_correspondence_Pulse.Lib.PCM.FractionalPreorder.pcm_composable))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_op; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,4-38,10); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,4-38,10)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,4-38,10); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,4-38,10)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.FractionalPreorder.pcm_op@tok @u0) @x1) @x2) @x3)
        @x4)
       (Pulse.Lib.PCM.FractionalPreorder.pcm_op @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.FractionalPreorder.pcm_op@tok @u0) @x1) @x2) @x3)
         @x4))
      :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_op @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_Pulse.Lib.PCM.FractionalPreorder.pcm_op.1))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_op@tok @u0))
    :qid token_correspondence_Pulse.Lib.PCM.FractionalPreorder.pcm_op))
  :named token_correspondence_Pulse.Lib.PCM.FractionalPreorder.pcm_op))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Preorder.extends; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(110,4-110,11); use=PulseCore.Preorder.fst(110,4-110,11)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Preorder.fst(110,4-110,11); use=PulseCore.Preorder.fst(110,4-110,11)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2)
       (PulseCore.Preorder.extends @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
      :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
      :qid token_correspondence_PulseCore.Preorder.extends.1))
    :pattern ((PulseCore.Preorder.extends@tok @u0))
    :qid token_correspondence_PulseCore.Preorder.extends))
  :named token_correspondence_PulseCore.Preorder.extends))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Preorder.extends'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(97,8-97,16); use=PulseCore.Preorder.fst(97,8-97,16)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Preorder.fst(97,8-97,16); use=PulseCore.Preorder.fst(97,8-97,16)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends_@tok @u0) @x1) @x2) @x3) @x4)
       (PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends_@tok @u0) @x1) @x2) @x3) @x4))
      :pattern ((PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_PulseCore.Preorder.extends_.1))
    :pattern ((PulseCore.Preorder.extends_@tok @u0))
    :qid token_correspondence_PulseCore.Preorder.extends_))
  :named token_correspondence_PulseCore.Preorder.extends_))
; Typing correspondence of token to term
;;; Fact-ids: Name PulseCore.Preorder.extends'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(97,8-97,16); use=PulseCore.Preorder.fst(97,8-97,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
      (HasType @x4 (PulseCore.Preorder.hist @u1 @x2 @x3))
      (HasType @x5 (PulseCore.Preorder.hist @u1 @x2 @x3)))
     (HasType (PulseCore.Preorder.extends_.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((PulseCore.Preorder.extends_.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5))
    :qid token_correspondence_PulseCore.Preorder.extends_.fuel_instrumented))
  :named token_correspondence_PulseCore.Preorder.extends_.fuel_instrumented))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(126,4-126,16); use=PulseCore.Preorder.fst(126,4-126,16)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Preorder.fst(126,4-126,16); use=PulseCore.Preorder.fst(126,4-126,16)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2)
       (PulseCore.Preorder.p_composable @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2))
      :pattern ((PulseCore.Preorder.p_composable @u0 @x1 @x2))
      :qid token_correspondence_PulseCore.Preorder.p_composable.1))
    :pattern ((PulseCore.Preorder.p_composable@tok @u0))
    :qid token_correspondence_PulseCore.Preorder.p_composable))
  :named token_correspondence_PulseCore.Preorder.p_composable))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(130,4-130,8); use=PulseCore.Preorder.fst(130,4-130,8)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Preorder.fst(130,4-130,8); use=PulseCore.Preorder.fst(130,4-130,8)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.p_op@tok @u0) @x1) @x2) @x3) @x4)
       (PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.p_op@tok @u0) @x1) @x2) @x3) @x4))
      :pattern ((PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_PulseCore.Preorder.p_op.1))
    :pattern ((PulseCore.Preorder.p_op@tok @u0))
    :qid token_correspondence_PulseCore.Preorder.p_op))
  :named token_correspondence_PulseCore.Preorder.p_op))
; Typing correspondence of token to term
;;; Fact-ids: Name PulseCore.Preorder.qhistory; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(87,8-87,16); use=PulseCore.Preorder.fst(87,8-87,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (HasType (PulseCore.Preorder.qhistory.fuel_instrumented @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((PulseCore.Preorder.qhistory.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_PulseCore.Preorder.qhistory.fuel_instrumented))
  :named token_correspondence_PulseCore.Preorder.qhistory.fuel_instrumented))
; tot_fun_Tm_abs_b402a0755c8a9078b07ea118441825c6
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (and
     (IsTotFun (Tm_abs_b402a0755c8a9078b07ea118441825c6 @u0 @x1 @x2))
     ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
     (forall ((@x3 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_b402a0755c8a9078b07ea118441825c6 @u0 @x1 @x2) @x3))
       :pattern ((ApplyTT (Tm_abs_b402a0755c8a9078b07ea118441825c6 @u0 @x1 @x2) @x3))
       :qid tot_fun_Tm_abs_b402a0755c8a9078b07ea118441825c6.1)))
    :pattern ((Tm_abs_b402a0755c8a9078b07ea118441825c6 @u0 @x1 @x2))
    :qid tot_fun_Tm_abs_b402a0755c8a9078b07ea118441825c6))
  :named tot_fun_Tm_abs_b402a0755c8a9078b07ea118441825c6))
; tot_fun_Tm_abs_c21cc9bf50cd4a59ab6919d038a55184
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(58,13-58,15); use=Pulse.Lib.PCM.FractionalPreorder.fst(58,13-58,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (IsTotFun (Tm_abs_c21cc9bf50cd4a59ab6919d038a55184 @u0 @x1 @x2))
    :pattern ((Tm_abs_c21cc9bf50cd4a59ab6919d038a55184 @u0 @x1 @x2))
    :qid tot_fun_Tm_abs_c21cc9bf50cd4a59ab6919d038a55184))
  :named tot_fun_Tm_abs_c21cc9bf50cd4a59ab6919d038a55184))
; tot_fun_Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (and
     (IsTotFun (Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734 @u0 @x1 @x2))
     ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
     (forall ((@x3 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734 @u0 @x1 @x2) @x3))
       :pattern ((ApplyTT (Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734 @u0 @x1 @x2) @x3))
       :qid tot_fun_Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734.1)))
    :pattern ((Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734 @u0 @x1 @x2))
    :qid tot_fun_Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734))
  :named tot_fun_Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.length @u0 @x1 @x2) Prims.nat))
    :pattern ((FStar.List.Tot.Base.length @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.length))
  :named typing_FStar.List.Tot.Base.length))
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
;;; Fact-ids: Name FStar.Preorder.preorder; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(33,5-33,13); use=FStar.Preorder.fst(33,5-33,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Preorder.preorder @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Preorder.preorder @u0 @x1))
    :qid typing_FStar.Preorder.preorder))
  :named typing_FStar.Preorder.preorder))
; free var typing
;;; Fact-ids: Name FStar.Preorder.preorder_rel; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(30,4-30,16); use=FStar.Preorder.fst(30,4-30,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.relation @u0 @x1)))
     (HasType (FStar.Preorder.preorder_rel @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Preorder.preorder_rel @u0 @x1 @x2))
    :qid typing_FStar.Preorder.preorder_rel))
  :named typing_FStar.Preorder.preorder_rel))
; free var typing
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(24,4-24,13); use=FStar.Preorder.fst(24,4-24,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.relation @u0 @x1)))
     (HasType (FStar.Preorder.reflexive @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Preorder.reflexive @u0 @x1 @x2))
    :qid typing_FStar.Preorder.reflexive))
  :named typing_FStar.Preorder.reflexive))
; free var typing
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,5-20,13); use=FStar.Preorder.fst(20,5-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Preorder.relation @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Preorder.relation @u0 @x1))
    :qid typing_FStar.Preorder.relation))
  :named typing_FStar.Preorder.relation))
; free var typing
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(27,4-27,14); use=FStar.Preorder.fst(27,4-27,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.relation @u0 @x1)))
     (HasType (FStar.Preorder.transitive @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Preorder.transitive @u0 @x1 @x2))
    :qid typing_FStar.Preorder.transitive))
  :named typing_FStar.Preorder.transitive))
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
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,11-578,13); use=Prims.fst(578,11-578,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (Prims.__proj__Cons__item__hd @u0 @x1 @x2) @x1))
    :pattern ((Prims.__proj__Cons__item__hd @u0 @x1 @x2))
    :qid typing_Prims.__proj__Cons__item__hd))
  :named typing_Prims.__proj__Cons__item__hd))
; free var typing
;;; Fact-ids: Name Prims.__proj__Cons__item__tl; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,20-578,22); use=Prims.fst(578,20-578,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (Prims.__proj__Cons__item__tl @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((Prims.__proj__Cons__item__tl @u0 @x1 @x2))
    :qid typing_Prims.__proj__Cons__item__tl))
  :named typing_Prims.__proj__Cons__item__tl))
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
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! ;; def=Prims.fst(181,11-181,15); use=Prims.fst(181,11-181,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.prop) (HasType @x1 Prims.prop))
     (HasType (Prims.l_or @x0 @x1) Prims.prop))
    :pattern ((Prims.l_or @x0 @x1))
    :qid typing_Prims.l_or))
  :named typing_Prims.l_or))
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
;;; Fact-ids: Name Pulse.Lib.Core.op_exists_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(95,6-95,13); use=Pulse.Lib.Core.fsti(95,6-95,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0)))
     (HasType (Pulse.Lib.Core.op_exists_Star @u0 @x1 @x2) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.op_exists_Star @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Core.op_exists_Star))
  :named typing_Pulse.Lib.Core.op_exists_Star))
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
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.mref; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(10,4-10,8); use=Pulse.Lib.MonotonicGhostRef.fst(10,4-10,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (Tm_type U_zero)) (HasType @x1 (FStar.Preorder.preorder U_zero @x0)))
     (HasType (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
    :qid typing_Pulse.Lib.MonotonicGhostRef.mref))
  :named typing_Pulse.Lib.MonotonicGhostRef.mref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.pts_to_pred; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-16,15); use=Pulse.Lib.MonotonicGhostRef.fst(16,4-16,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 PulseCore.FractionalPermission.perm)
      (HasType @x4 @x1)
      (HasType @x5 (PulseCore.Preorder.vhist @u0 @x1 @x2)))
     (HasType (Pulse.Lib.MonotonicGhostRef.pts_to_pred @u0 @x1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((Pulse.Lib.MonotonicGhostRef.pts_to_pred @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.Lib.MonotonicGhostRef.pts_to_pred))
  :named typing_Pulse.Lib.MonotonicGhostRef.pts_to_pred))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(61,4-61,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(61,4-61,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l @u0 @x1 @x2)
      (FStar.PCM.lem_assoc_l
       @u0
       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2)
       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u0 @x1 @x2))))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l @u0 @x1 @x2))
    :qid typing_Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l))
  :named typing_Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(64,4-64,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(64,4-64,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r @u0 @x1 @x2)
      (FStar.PCM.lem_assoc_r
       @u0
       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2)
       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u0 @x1 @x2))))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r @u0 @x1 @x2))
    :qid typing_Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r))
  :named typing_Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(57,4-57,22); use=Pulse.Lib.PCM.FractionalPreorder.fst(57,4-57,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative @u0 @x1 @x2)
      (FStar.PCM.lem_commutative
       @u0
       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2)
       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u0 @x1 @x2))))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative @u0 @x1 @x2))
    :qid typing_Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative))
  :named typing_Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(75,4-75,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(75,4-75,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit @u0 @x1 @x2)
      (FStar.PCM.lem_is_unit
       @u0
       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2)
       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u0 @x1 @x2))))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit @u0 @x1 @x2))
    :qid typing_Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit))
  :named typing_Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_pcm; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(81,4-81,10); use=Pulse.Lib.PCM.FractionalPreorder.fst(81,4-81,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm @u0 @x1 @x2)
      (FStar.PCM.pcm @u0 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2))))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_pcm @u0 @x1 @x2))
    :qid typing_Pulse.Lib.PCM.FractionalPreorder.fp_pcm))
  :named typing_Pulse.Lib.PCM.FractionalPreorder.fp_pcm))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_pcm'; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(51,4-51,11); use=Pulse.Lib.PCM.FractionalPreorder.fst(51,4-51,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u0 @x1 @x2)
      (FStar.PCM.pcm_ @u0 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2))))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u0 @x1 @x2))
    :qid typing_Pulse.Lib.PCM.FractionalPreorder.fp_pcm_))
  :named typing_Pulse.Lib.PCM.FractionalPreorder.fp_pcm_))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_carrier; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(26,5-26,16); use=Pulse.Lib.PCM.FractionalPreorder.fst(26,5-26,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2))
    :qid typing_Pulse.Lib.PCM.FractionalPreorder.pcm_carrier))
  :named typing_Pulse.Lib.PCM.FractionalPreorder.pcm_carrier))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,4-28,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,4-28,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2)
      (FStar.PCM.symrel @u0 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2))))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2))
    :qid typing_Pulse.Lib.PCM.FractionalPreorder.pcm_composable))
  :named typing_Pulse.Lib.PCM.FractionalPreorder.pcm_composable))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_one; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(49,4-49,11); use=Pulse.Lib.PCM.FractionalPreorder.fst(49,4-49,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (Pulse.Lib.PCM.FractionalPreorder.pcm_one @u0 @x1 @x2)
      (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2)))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_one @u0 @x1 @x2))
    :qid typing_Pulse.Lib.PCM.FractionalPreorder.pcm_one))
  :named typing_Pulse.Lib.PCM.FractionalPreorder.pcm_one))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_op; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,4-38,10); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,4-38,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2))
      (HasType @x4 (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u0 @x1 @x2 @x3)))
     (HasType
      (Pulse.Lib.PCM.FractionalPreorder.pcm_op @u0 @x1 @x2 @x3 @x4)
      (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2)))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_op @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.PCM.FractionalPreorder.pcm_op))
  :named typing_Pulse.Lib.PCM.FractionalPreorder.pcm_op))
; free var typing
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named typing_PulseCore.FractionalPermission.perm))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.curval; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(220,4-220,10); use=PulseCore.Preorder.fst(220,4-220,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.vhist @u0 @x1 @x2)))
     (HasType (PulseCore.Preorder.curval @u0 @x1 @x2 @x3) @x1))
    :pattern ((PulseCore.Preorder.curval @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.Preorder.curval))
  :named typing_PulseCore.Preorder.curval))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.extends; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(110,4-110,11); use=PulseCore.Preorder.fst(110,4-110,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (PulseCore.Preorder.extends @u0 @x1 @x2)
      (FStar.Preorder.preorder @u0 (PulseCore.Preorder.hist @u0 @x1 @x2))))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid typing_PulseCore.Preorder.extends))
  :named typing_PulseCore.Preorder.extends))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.extends'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(97,8-97,16); use=PulseCore.Preorder.fst(97,8-97,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.hist @u0 @x1 @x2))
      (HasType @x4 (PulseCore.Preorder.hist @u0 @x1 @x2)))
     (HasType (PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.Preorder.extends_))
  :named typing_PulseCore.Preorder.extends_))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.hist; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(94,4-94,8); use=PulseCore.Preorder.fst(94,4-94,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType (PulseCore.Preorder.hist @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((PulseCore.Preorder.hist @u0 @x1 @x2))
    :qid typing_PulseCore.Preorder.hist))
  :named typing_PulseCore.Preorder.hist))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(126,4-126,16); use=PulseCore.Preorder.fst(126,4-126,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (PulseCore.Preorder.p_composable @u0 @x1 @x2)
      (FStar.PCM.symrel @u0 (PulseCore.Preorder.hist @u0 @x1 @x2))))
    :pattern ((PulseCore.Preorder.p_composable @u0 @x1 @x2))
    :qid typing_PulseCore.Preorder.p_composable))
  :named typing_PulseCore.Preorder.p_composable))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(130,4-130,8); use=PulseCore.Preorder.fst(130,4-130,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.hist @u0 @x1 @x2))
      (HasType @x4 (Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1 @u0 @x1 @x2 @x3)))
     (HasType (PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4) (PulseCore.Preorder.hist @u0 @x1 @x2)))
    :pattern ((PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.Preorder.p_op))
  :named typing_PulseCore.Preorder.p_op))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.qhistory; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(87,8-87,16); use=PulseCore.Preorder.fst(87,8-87,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (PulseCore.Preorder.qhistory @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((PulseCore.Preorder.qhistory @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.Preorder.qhistory))
  :named typing_PulseCore.Preorder.qhistory))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.vhist; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(217,4-217,9); use=PulseCore.Preorder.fst(217,4-217,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType (PulseCore.Preorder.vhist @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((PulseCore.Preorder.vhist @u0 @x1 @x2))
    :qid typing_PulseCore.Preorder.vhist))
  :named typing_PulseCore.Preorder.vhist))
; typing_Tm_abs_2731b09397256d9a47374d9f82e2d034
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(25,2-25,23); use=FStar.Preorder.fst(25,2-25,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_2731b09397256d9a47374d9f82e2d034 @x0 @u1 @x2))
    :qid typing_Tm_abs_2731b09397256d9a47374d9f82e2d034))
  :named typing_Tm_abs_2731b09397256d9a47374d9f82e2d034))
; typing_Tm_abs_4d7461c84c1410d28d3e23e60453127f
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_pcm; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(87,21-87,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(87,21-87,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_4d7461c84c1410d28d3e23e60453127f @u0 @x1 @x2)
     (Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d @u0 @x1 @x2))
    :pattern ((Tm_abs_4d7461c84c1410d28d3e23e60453127f @u0 @x1 @x2))
    :qid typing_Tm_abs_4d7461c84c1410d28d3e23e60453127f))
  :named typing_Tm_abs_4d7461c84c1410d28d3e23e60453127f))
; typing_Tm_abs_5fa10f0f276cff829eebea92291b7a59
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(127,15-127,41); use=PulseCore.Preorder.fst(127,15-127,41)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_5fa10f0f276cff829eebea92291b7a59 @u0 @x1 @x2)
     (Tm_arrow_bba605a74b44ed1489e475ecb5b72988 @u0 @x1 @x2))
    :pattern ((Tm_abs_5fa10f0f276cff829eebea92291b7a59 @u0 @x1 @x2))
    :qid typing_Tm_abs_5fa10f0f276cff829eebea92291b7a59))
  :named typing_Tm_abs_5fa10f0f276cff829eebea92291b7a59))
; typing_Tm_abs_c1c338e0740cd918cd4bf02eb9236389
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(30,2-36,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(30,2-36,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_c1c338e0740cd918cd4bf02eb9236389 @u0 @x1 @x2)
     (Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83 @u0 @x1 @x2))
    :pattern ((Tm_abs_c1c338e0740cd918cd4bf02eb9236389 @u0 @x1 @x2))
    :qid typing_Tm_abs_c1c338e0740cd918cd4bf02eb9236389))
  :named typing_Tm_abs_c1c338e0740cd918cd4bf02eb9236389))
; typing_Tm_abs_cafb707b7f037edb87efddab40dde2b8
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,15-28,60); use=FStar.Preorder.fst(28,15-28,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x0 @u1 @x2))
    :qid typing_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
  :named typing_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
; typing_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,21-28,60); use=FStar.Preorder.fst(28,21-28,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
  :named typing_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
; typing_Tm_abs_e0f4762bfbd4803896d91b951f187426
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,21-28,60); use=FStar.Preorder.fst(28,21-28,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_e0f4762bfbd4803896d91b951f187426 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_e0f4762bfbd4803896d91b951f187426))
  :named typing_Tm_abs_e0f4762bfbd4803896d91b951f187426))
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
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_d652d980115a9916ad1b8f63243a1637 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(217,42-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(31,2-33,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d652d980115a9916ad1b8f63243a1637))
  :named refinement_kinding_Tm_refine_d652d980115a9916ad1b8f63243a1637))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(217,42-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(31,2-33,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Preorder.hist U_zero @x2 @x3))
      ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(31,2-33,28)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_d652d980115a9916ad1b8f63243a1637))
  :named refinement_interpretation_Tm_refine_d652d980115a9916ad1b8f63243a1637))
; haseq for Tm_refine_d652d980115a9916ad1b8f63243a1637
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(217,42-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(31,2-33,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (PulseCore.Preorder.hist U_zero @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1))))
    :qid haseqTm_refine_d652d980115a9916ad1b8f63243a1637))
  :named haseqTm_refine_d652d980115a9916ad1b8f63243a1637))


; h: PulseCore.Preorder.hist p {Cons? h} -> slprop
(declare-fun Tm_arrow_bf9521033191e30f1f051ffc625e67bb (Term Term) Term)
; kinding_Tm_arrow_bf9521033191e30f1f051ffc625e67bb
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(217,42-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(31,2-31,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_bf9521033191e30f1f051ffc625e67bb @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_arrow_bf9521033191e30f1f051ffc625e67bb @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid kinding_Tm_arrow_bf9521033191e30f1f051ffc625e67bb))
  :named kinding_Tm_arrow_bf9521033191e30f1f051ffc625e67bb))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(217,42-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(31,2-31,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_bf9521033191e30f1f051ffc625e67bb @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_bf9521033191e30f1f051ffc625e67bb @x2 @x3)))
    :qid Pulse.Lib.MonotonicGhostRef_pre_typing_Tm_arrow_bf9521033191e30f1f051ffc625e67bb))
  :named Pulse.Lib.MonotonicGhostRef_pre_typing_Tm_arrow_bf9521033191e30f1f051ffc625e67bb))
; interpretation_Tm_arrow_bf9521033191e30f1f051ffc625e67bb
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(217,42-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(31,2-31,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_bf9521033191e30f1f051ffc625e67bb @x1 @x2))
     (and
      ;; def=PulseCore.Preorder.fst(217,42-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(31,2-31,9)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x1 @x2))
         (HasType (ApplyTT @x0 @x3) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.MonotonicGhostRef_interpretation_Tm_arrow_bf9521033191e30f1f051ffc625e67bb.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_bf9521033191e30f1f051ffc625e67bb @x1 @x2)))
    :qid Pulse.Lib.MonotonicGhostRef_interpretation_Tm_arrow_bf9521033191e30f1f051ffc625e67bb))
  :named Pulse.Lib.MonotonicGhostRef_interpretation_Tm_arrow_bf9521033191e30f1f051ffc625e67bb))
(declare-fun Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9 (Term Term Term Term Term) Term)
; typing_Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(32,4-33,28); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-33,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9 @x0 @x1 @x2 @x3 @x4)
     (Tm_arrow_bf9521033191e30f1f051ffc625e67bb @x0 @x1))
    :pattern ((Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9 @x0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9))
  :named typing_Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9))
; interpretation_Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(32,4-33,28); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-33,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9 @x1 @x2 @x3 @x4 @x5) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.GhostPCMReference.pts_to
       U_zero
       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x1 @x2)
       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x1 @x2)
       @x3
       (FStar.Pervasives.Native.Mktuple2
        U_zero
        U_zero
        (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
        (PulseCore.Preorder.hist U_zero @x1 @x2)
        (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x4)
        @x0))
      (Pulse.Lib.Core.pure (Pulse.Lib.MonotonicGhostRef.pts_to_pred U_zero @x1 @x2 @x4 @x5 @x0))))
    :pattern ((ApplyTT (Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9 @x1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9))
  :named interpretation_Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9))
; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: t).
;   (* - Could not prove post-condition *)
;   Pulse.Lib.Core.timeless (exists* (h: PulseCore.Preorder.hist p {Cons? h}).
;         Pulse.Lib.GhostPCMReference.pts_to r (FStar.Pervasives.Native.Some f, h) **
;         Pulse.Lib.Core.pure (Pulse.Lib.MonotonicGhostRef.pts_to_pred f v h))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pts_to'’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 @x0))
      ;; def=Pulse.Lib.Core.fsti(75,33-75,43); use=Pulse.Lib.MonotonicGhostRef.fst(31,2-33,28)
      (or
       label_1
       ;; def=Pulse.Lib.Core.fsti(75,33-75,43); use=Pulse.Lib.MonotonicGhostRef.fst(31,2-33,28)
       (Valid
        ;; def=Pulse.Lib.Core.fsti(75,33-75,43); use=Pulse.Lib.MonotonicGhostRef.fst(31,2-33,28)
        (Pulse.Lib.Core.timeless
         (Pulse.Lib.Core.op_exists_Star
          U_zero
          (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)
          (Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9 @x0 @x1 @x2 @x3 @x4))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.pts_to', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Pulse.Lib.Core.timeless_slprop () Term)
(declare-fun Pulse.Lib.MonotonicGhostRef.pts_to (Term Term Term Term Term) Term)
(declare-fun Pulse.Lib.MonotonicGhostRef.pts_to_ (Term Term Term Term Term) Term)
(declare-fun Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9 (Term Term Term Term Term) Term)
; h: PulseCore.Preorder.hist p {Cons? h} -> slprop
(declare-fun Tm_arrow_bf9521033191e30f1f051ffc625e67bb (Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_871d4c483a400b90d0aaa19c61422280 () Term)
(declare-fun Tm_refine_d652d980115a9916ad1b8f63243a1637 (Term Term) Term)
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
; interpretation_Tm_arrow_bf9521033191e30f1f051ffc625e67bb
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.pts_to'; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=PulseCore.Preorder.fst(217,42-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(31,2-31,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_bf9521033191e30f1f051ffc625e67bb @x1 @x2))
     (and
      ;; def=PulseCore.Preorder.fst(217,42-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(31,2-31,9)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x1 @x2))
         (HasType (ApplyTT @x0 @x3) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.MonotonicGhostRef_interpretation_Tm_arrow_bf9521033191e30f1f051ffc625e67bb.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_bf9521033191e30f1f051ffc625e67bb @x1 @x2)))
    :qid Pulse.Lib.MonotonicGhostRef_interpretation_Tm_arrow_bf9521033191e30f1f051ffc625e67bb))
  :named Pulse.Lib.MonotonicGhostRef_interpretation_Tm_arrow_bf9521033191e30f1f051ffc625e67bb))
; Equation for Pulse.Lib.MonotonicGhostRef.pts_to'
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.pts_to'; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(25,4-25,11); use=Pulse.Lib.MonotonicGhostRef.fst(25,4-25,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.MonotonicGhostRef.pts_to_ @x0 @x1 @x2 @x3 @x4)
     (Pulse.Lib.Core.op_exists_Star
      U_zero
      (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)
      (Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9 @x0 @x1 @x2 @x3 @x4)))
    :pattern ((Pulse.Lib.MonotonicGhostRef.pts_to_ @x0 @x1 @x2 @x3 @x4))
    :qid defn_equation_Pulse.Lib.MonotonicGhostRef.pts_to_))
  :named defn_equation_Pulse.Lib.MonotonicGhostRef.pts_to_))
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
; Equation for Pulse.Lib.Core.timeless_slprop
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (= Pulse.Lib.Core.timeless_slprop Tm_refine_871d4c483a400b90d0aaa19c61422280)
  :named equation_Pulse.Lib.Core.timeless_slprop))
; Equation for Pulse.Lib.MonotonicGhostRef.pts_to
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.pts_to; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(35,4-35,10); use=Pulse.Lib.MonotonicGhostRef.fst(35,4-35,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.MonotonicGhostRef.pts_to @x0 @x1 @x2 @x3 @x4)
     (Pulse.Lib.MonotonicGhostRef.pts_to_ @x0 @x1 @x2 @x3 @x4))
    :pattern ((Pulse.Lib.MonotonicGhostRef.pts_to @x0 @x1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.MonotonicGhostRef.pts_to))
  :named equation_Pulse.Lib.MonotonicGhostRef.pts_to))
; Equation for Pulse.Lib.MonotonicGhostRef.pts_to'
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.pts_to'; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(25,4-25,11); use=Pulse.Lib.MonotonicGhostRef.fst(25,4-25,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (Pulse.Lib.MonotonicGhostRef.pts_to_ @x0 @x1 @x2 @x3 @x4))
     ;; def=Pulse.Lib.MonotonicGhostRef.fst(31,2-33,28); use=Pulse.Lib.MonotonicGhostRef.fst(31,2-33,28)
     (Valid
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(31,2-33,28); use=Pulse.Lib.MonotonicGhostRef.fst(31,2-33,28)
      (Pulse.Lib.Core.op_exists_Star
       U_zero
       (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)
       (Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9 @x0 @x1 @x2 @x3 @x4))))
    :pattern ((Pulse.Lib.MonotonicGhostRef.pts_to_ @x0 @x1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.MonotonicGhostRef.pts_to_))
  :named equation_Pulse.Lib.MonotonicGhostRef.pts_to_))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.timeless_slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_Pulse.Lib.Core.timeless_slprop))
; haseq for Tm_refine_871d4c483a400b90d0aaa19c61422280
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (iff
   (Valid
    (Prims.hasEq
     (U_succ (U_succ (U_succ (U_succ U_zero))))
     Tm_refine_871d4c483a400b90d0aaa19c61422280))
   (Valid (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) Pulse.Lib.Core.slprop)))
  :named haseqTm_refine_871d4c483a400b90d0aaa19c61422280))
; haseq for Tm_refine_d652d980115a9916ad1b8f63243a1637
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.pts_to'; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=PulseCore.Preorder.fst(217,42-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(20,14-20,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (PulseCore.Preorder.hist U_zero @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1))))
    :qid haseqTm_refine_d652d980115a9916ad1b8f63243a1637))
  :named haseqTm_refine_d652d980115a9916ad1b8f63243a1637))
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
; interpretation_Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.pts_to'; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(32,4-33,28); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-33,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9 @x1 @x2 @x3 @x4 @x5) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.GhostPCMReference.pts_to
       U_zero
       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x1 @x2)
       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x1 @x2)
       @x3
       (FStar.Pervasives.Native.Mktuple2
        U_zero
        U_zero
        (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
        (PulseCore.Preorder.hist U_zero @x1 @x2)
        (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x4)
        @x0))
      (Pulse.Lib.Core.pure (Pulse.Lib.MonotonicGhostRef.pts_to_pred U_zero @x1 @x2 @x4 @x5 @x0))))
    :pattern ((ApplyTT (Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9 @x1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9))
  :named interpretation_Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9))
; kinding_Tm_arrow_bf9521033191e30f1f051ffc625e67bb
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.pts_to'; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=PulseCore.Preorder.fst(217,42-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(31,2-31,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_bf9521033191e30f1f051ffc625e67bb @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_arrow_bf9521033191e30f1f051ffc625e67bb @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid kinding_Tm_arrow_bf9521033191e30f1f051ffc625e67bb))
  :named kinding_Tm_arrow_bf9521033191e30f1f051ffc625e67bb))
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
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(75,22-75,45); use=Pulse.Lib.Core.fsti(75,22-75,45)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_871d4c483a400b90d0aaa19c61422280)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Core.slprop)
      ;; def=Pulse.Lib.Core.fsti(75,33-75,43); use=Pulse.Lib.Core.fsti(75,33-75,43)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(75,33-75,43); use=Pulse.Lib.Core.fsti(75,33-75,43)
       (Pulse.Lib.Core.timeless @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_871d4c483a400b90d0aaa19c61422280))
    :qid refinement_interpretation_Tm_refine_871d4c483a400b90d0aaa19c61422280))
  :named refinement_interpretation_Tm_refine_871d4c483a400b90d0aaa19c61422280))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.pts_to'; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=PulseCore.Preorder.fst(217,42-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(20,14-20,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Preorder.hist U_zero @x2 @x3))
      ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(20,14-20,38)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_d652d980115a9916ad1b8f63243a1637))
  :named refinement_interpretation_Tm_refine_d652d980115a9916ad1b8f63243a1637))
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
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Tm_refine_871d4c483a400b90d0aaa19c61422280
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named refinement_kinding_Tm_refine_871d4c483a400b90d0aaa19c61422280))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.pts_to'; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=PulseCore.Preorder.fst(217,42-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(20,14-20,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d652d980115a9916ad1b8f63243a1637))
  :named refinement_kinding_Tm_refine_d652d980115a9916ad1b8f63243a1637))
; refinement kinding
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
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
;;; Fact-ids: Name Pulse.Lib.Core.timeless_slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.timeless_slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_Pulse.Lib.Core.timeless_slprop))
; free var typing
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.pts_to; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(35,4-35,10); use=Pulse.Lib.MonotonicGhostRef.fst(35,4-35,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
      (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
      (HasType @x3 PulseCore.FractionalPermission.perm)
      (HasType @x4 @x0))
     (HasType (Pulse.Lib.MonotonicGhostRef.pts_to @x0 @x1 @x2 @x3 @x4) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.MonotonicGhostRef.pts_to @x0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.MonotonicGhostRef.pts_to))
  :named typing_Pulse.Lib.MonotonicGhostRef.pts_to))
; free var typing
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.pts_to'; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(25,4-25,11); use=Pulse.Lib.MonotonicGhostRef.fst(25,4-25,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
      (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
      (HasType @x3 PulseCore.FractionalPermission.perm)
      (HasType @x4 @x0))
     (HasType
      (Pulse.Lib.MonotonicGhostRef.pts_to_ @x0 @x1 @x2 @x3 @x4)
      Pulse.Lib.Core.timeless_slprop))
    :pattern ((Pulse.Lib.MonotonicGhostRef.pts_to_ @x0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.MonotonicGhostRef.pts_to_))
  :named typing_Pulse.Lib.MonotonicGhostRef.pts_to_))
; typing_Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.pts_to'; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(32,4-33,28); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-33,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9 @x0 @x1 @x2 @x3 @x4)
     (Tm_arrow_bf9521033191e30f1f051ffc625e67bb @x0 @x1))
    :pattern ((Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9 @x0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9))
  :named typing_Tm_abs_2e5f14c48bd13cd6e122c5ef84c008a9))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Core.timeless (Pulse.Lib.MonotonicGhostRef.pts_to r v) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pts_to_is_timeless’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.MonotonicGhostRef.fst(37,71-37,73)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=Pulse.Lib.MonotonicGhostRef.fsti(25,8-25,34); use=Pulse.Lib.MonotonicGhostRef.fst(37,71-37,73)
              (or
               label_2
               ;; def=Pulse.Lib.MonotonicGhostRef.fsti(25,8-25,34); use=Pulse.Lib.MonotonicGhostRef.fst(37,71-37,73)
               (Valid
                ;; def=Pulse.Lib.MonotonicGhostRef.fsti(25,8-25,34); use=Pulse.Lib.MonotonicGhostRef.fst(37,71-37,73)
                (Pulse.Lib.Core.timeless (Pulse.Lib.MonotonicGhostRef.pts_to @x0 @x1 @x2 @x3 @x4)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.MonotonicGhostRef.fst(37,71-37,73)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.MonotonicGhostRef.fst(37,71-37,73)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.MonotonicGhostRef.fst(37,71-37,73)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.MonotonicGhostRef.fst(37,71-37,73)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.pts_to_is_timeless, 1)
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
(declare-fun Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(94,41-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-45,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9))
  :named refinement_kinding_Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(94,41-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-45,9)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-45,9)
      (Valid
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-45,9)
       (PulseCore.Preorder.qhistory U_zero @x2 @x3 @x1))
      ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-45,9)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9))
  :named refinement_interpretation_Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9))
; haseq for Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(94,41-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-45,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1))))
    :qid haseqTm_refine_1dd25fd11f9b3fab4326e254ea2244b9))
  :named haseqTm_refine_1dd25fd11f9b3fab4326e254ea2244b9))


; _: l: list t {PulseCore.Preorder.qhistory p l /\ Cons? l} -> slprop
(declare-fun Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b (Term Term) Term)
; kinding_Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(94,41-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-47,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid kinding_Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b))
  :named kinding_Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(94,41-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-47,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b @x2 @x3)))
    :qid Pulse.Lib.MonotonicGhostRef_pre_typing_Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b))
  :named Pulse.Lib.MonotonicGhostRef_pre_typing_Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b))
; interpretation_Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(94,41-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-47,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b @x1 @x2))
     (and
      ;; def=PulseCore.Preorder.fst(94,41-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-47,54)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x1 @x2))
         (HasType (ApplyTT @x0 @x3) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.MonotonicGhostRef_interpretation_Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b @x1 @x2)))
    :qid Pulse.Lib.MonotonicGhostRef_interpretation_Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b))
  :named Pulse.Lib.MonotonicGhostRef_interpretation_Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b))




(declare-fun Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df (Term Term Term Term) Term)
; typing_Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-47,54); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-47,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df @x0 @x1 @x2 @x3)
     (Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b @x0 @x1))
    :pattern ((Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df @x0 @x1 @x2 @x3))
    :qid typing_Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df))
  :named typing_Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df))
; interpretation_Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-47,54); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-47,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df @x1 @x2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.GhostPCMReference.pts_to
       U_zero
       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x1 @x2)
       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x1 @x2)
       @x3
       (FStar.Pervasives.Native.Mktuple2
        U_zero
        U_zero
        (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
        (PulseCore.Preorder.hist U_zero @x1 @x2)
        (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
        @x0))
      (Pulse.Lib.Core.pure
       (Prims.l_and
        (Prims.b2t (Prims.uu___is_Cons U_zero @x1 @x0))
        (Prims.eq2 U_zero @x1 (PulseCore.Preorder.curval U_zero @x1 @x2 @x0) @x4)))))
    :pattern ((ApplyTT (Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df @x1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df))
  :named interpretation_Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df))









; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (v: t).
;   (* - Could not prove post-condition *)
;   (forall (h: l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}).
;       (* - Could not prove post-condition *)
;       (PulseCore.Preorder.qhistory p h /\ Cons? h ==> PulseCore.Preorder.qhistory p h) /\
;       (forall (any_result: l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}).
;           h == any_result ==>
;           (forall (any_result:
;               FStar.Pervasives.Native.option PulseCore.FractionalPermission.perm &
;               PulseCore.Preorder.hist p).
;               (FStar.Pervasives.Native.None, h) == any_result ==>
;               (forall (any_result: Pulse.Lib.Core.slprop).
;                   Pulse.Lib.GhostPCMReference.pts_to r (FStar.Pervasives.Native.None, h) ==
;                   any_result ==>
;                   Cons? h ==>
;                   PulseCore.Preorder.qhistory p h /\ Cons? h ==>
;                   PulseCore.Preorder.qhistory p h /\ Cons? h)))) /\
;   (forall (any_result:
;       (_: l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l} -> Pulse.Lib.Core.slprop)).
;       (fun h ->
;           Pulse.Lib.GhostPCMReference.pts_to r (FStar.Pervasives.Native.None, h) **
;           Pulse.Lib.Core.pure (Cons? h /\ PulseCore.Preorder.curval h == v)) ==
;       any_result ==>
;       (forall (any_result: Pulse.Lib.Core.slprop).
;           (exists* (h: l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}).
;               Pulse.Lib.GhostPCMReference.pts_to r (FStar.Pervasives.Native.None, h) **
;               Pulse.Lib.Core.pure (Cons? h /\ PulseCore.Preorder.curval h == v)) ==
;           any_result ==>
;           Pulse.Lib.Core.timeless (exists* (h:
;                 l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}).
;                 Pulse.Lib.GhostPCMReference.pts_to r (FStar.Pervasives.Native.None, h) **
;                 Pulse.Lib.Core.pure (Cons? h /\ PulseCore.Preorder.curval h == v))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let snapshot'’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-47,54)
      (and
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(45,2-47,54); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-47,54)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-47,54)
          (and
           (implies
            ;; def=PulseCore.Preorder.fst(94,50-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(46,23-46,24)
            (and
             ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(46,23-46,24)
             (Valid
              ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(46,23-46,24)
              (PulseCore.Preorder.qhistory U_zero @x0 @x1 @x4))
             ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(46,23-46,24)
             (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x0 @x4)))
            ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(46,23-46,24)
            (or
             label_1
             ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(46,23-46,24)
             (Valid
              ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(46,23-46,24)
              (PulseCore.Preorder.qhistory U_zero @x0 @x1 @x4))))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-47,54)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1))
               ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-47,54)
               (= @x4 @x5))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-47,54)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType
                   @x6
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    U_zero
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist U_zero @x0 @x1)))
                  ;; def=Pulse.Lib.GhostPCMReference.fsti(48,5-48,6); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-47,54)
                  (=
                   (FStar.Pervasives.Native.Mktuple2
                    U_zero
                    U_zero
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist U_zero @x0 @x1)
                    (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
                    @x4)
                   @x6))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-47,54)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 Pulse.Lib.Core.slprop)
                     ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-47,54)
                     (=
                      (Pulse.Lib.GhostPCMReference.pts_to
                       U_zero
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
                       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
                       @x2
                       (FStar.Pervasives.Native.Mktuple2
                        U_zero
                        U_zero
                        (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                        (PulseCore.Preorder.hist U_zero @x0 @x1)
                        (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
                        @x4))
                      @x7)
                     ;; def=Pulse.Lib.MonotonicGhostRef.fst(47,10-47,17); use=Pulse.Lib.MonotonicGhostRef.fst(47,10-47,17)
                     (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x0 @x4))
                     ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(47,47-47,48)
                     (Valid
                      ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(47,47-47,48)
                      (PulseCore.Preorder.qhistory U_zero @x0 @x1 @x4))
                     ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(47,47-47,48)
                     (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x0 @x4)))
                    ;; def=PulseCore.Preorder.fst(94,50-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(47,47-47,48)
                    (and
                     ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(47,47-47,48)
                     (or
                      label_2
                      ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(47,47-47,48)
                      (Valid
                       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(47,47-47,48)
                       (PulseCore.Preorder.qhistory U_zero @x0 @x1 @x4)))
                     ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(47,47-47,48)
                     (or
                      label_3
                      ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(47,47-47,48)
                      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x0 @x4)))))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-47,54)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b @x0 @x1))
           ;; def=Pulse.Lib.Core.fsti(95,27-95,28); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-47,54)
           (= (Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df @x0 @x1 @x2 @x3) @x4))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-47,54)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Pulse.Lib.Core.slprop)
              ;; def=Pulse.Lib.MonotonicGhostRef.fst(44,2-47,54); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-47,54)
              (=
               (Pulse.Lib.Core.op_exists_Star
                U_zero
                (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)
                (Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df @x0 @x1 @x2 @x3))
               @x5))
             ;; def=Pulse.Lib.Core.fsti(75,33-75,43); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-47,54)
             (or
              label_4
              ;; def=Pulse.Lib.Core.fsti(75,33-75,43); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-47,54)
              (Valid
               ;; def=Pulse.Lib.Core.fsti(75,33-75,43); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-47,54)
               (Pulse.Lib.Core.timeless
                (Pulse.Lib.Core.op_exists_Star
                 U_zero
                 (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)
                 (Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df @x0 @x1 @x2 @x3))))))
            :qid @query.6)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.snapshot', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.empty (Universe Term) Term)
(declare-fun FStar.GhostSet.mem (Universe Term Term Term) Term)
(declare-fun FStar.GhostSet.set (Universe Term) Term)
(declare-fun Pulse.Lib.Core.emp_inames (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.iname () Term)
(declare-fun Pulse.Lib.Core.inames () Term)
(declare-fun Pulse.Lib.Core.on (Term Term) Term)
(declare-fun Pulse.Lib.Core.stt_ghost (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.GhostPCMReference.pts_to_placeless (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.Loc.loc_id () Term)
(declare-fun Pulse.Lib.Send.anywhere (Term) Term)
(declare-fun Pulse.Lib.Send.anywhere@tok () Term)
(declare-fun Pulse.Lib.Send.is_send_across (Term Term Term) Term)
(declare-fun Pulse.Lib.Send.placeless (Term) Term)
(declare-fun Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 (Term Term) Term)
(declare-fun Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df (Term Term Term Term) Term)
; _: Pulse.Lib.Loc.loc_id -> b
(declare-fun Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e (Term) Term)
; l: Pulse.Lib.Loc.loc_id -> Prims.unit
(declare-fun Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942 () Term)
; l: Pulse.Lib.Loc.loc_id -> l': Pulse.Lib.Loc.loc_id{g l == g l'}   -> ghost fn        requires Pulse.Lib.Core.on l p        ensures Pulse.Lib.Core.on l' p
(declare-fun Tm_arrow_98df6b662e2a6f23d0631625934df29a (Term Term) Term)
; h: l: list t {PulseCore.Preorder.qhistory p l /\ Cons? l} -> slprop
(declare-fun Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b (Term Term) Term)
; _: Prims.unit -> slprop
(declare-fun Tm_arrow_fe09f3fa74dd84809b56f82e01aea392 () Term)
(declare-fun Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 (Term Term) Term)
(declare-fun Tm_refine_f8054487d11620960cfe08a12ee2a7a5 (Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Send.placeless; Namespace Pulse.Lib.Send
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.Send.anywhere@tok))
  :named @kick_partial_app_8fcaf3638582e9798d7734236e934e0c))
; interpretation_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392
;;; Fact-ids: Name Pulse.Lib.Core.loc_dup; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(460,15-527,30); use=Pulse.Lib.Core.fsti(527,16-527,25)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
     (and
      ;; def=Pulse.Lib.Core.fsti(460,15-527,30); use=Pulse.Lib.Core.fsti(527,16-527,25)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.unit) (HasType (ApplyTT @x0 @x1) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Core_interpretation_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_fe09f3fa74dd84809b56f82e01aea392))
    :qid Pulse.Lib.Core_interpretation_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392))
  :named Pulse.Lib.Core_interpretation_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392))
; interpretation_Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.snapshot'; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=PulseCore.Preorder.fst(94,41-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-45,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b @x1 @x2))
     (and
      ;; def=PulseCore.Preorder.fst(94,41-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-45,9)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x1 @x2))
         (HasType (ApplyTT @x0 @x3) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.MonotonicGhostRef_interpretation_Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b @x1 @x2)))
    :qid Pulse.Lib.MonotonicGhostRef_interpretation_Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b))
  :named Pulse.Lib.MonotonicGhostRef_interpretation_Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b))
; interpretation_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(29,22-29,41); use=Pulse.Lib.Send.fsti(29,35-29,46)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x1))
     (and
      ;; def=Pulse.Lib.Send.fsti(29,22-29,41); use=Pulse.Lib.Send.fsti(29,35-29,46)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 Pulse.Lib.Loc.loc_id) (HasType (ApplyTT @x0 @x2) @x1))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x1)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e))
; interpretation_Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942
;;; Fact-ids: Name Pulse.Lib.Send.anywhere; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(32,29-32,41); use=Pulse.Lib.Send.fsti(32,29-32,41)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942)
     (and
      ;; def=Pulse.Lib.Send.fsti(32,29-32,41); use=Pulse.Lib.Send.fsti(32,29-32,41)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Pulse.Lib.Loc.loc_id) (HasType (ApplyTT @x0 @x1) Prims.unit))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942))
; interpretation_Tm_arrow_98df6b662e2a6f23d0631625934df29a
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,4-30,96); use=Pulse.Lib.Send.fsti(30,4-30,96)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_98df6b662e2a6f23d0631625934df29a @x1 @x2))
     (and
      ;; def=Pulse.Lib.Send.fsti(30,4-30,96); use=Pulse.Lib.Send.fsti(30,4-30,96)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 Pulse.Lib.Loc.loc_id)
          (HasType @x4 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x1 @x3)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x3) @x4)
          (Pulse.Lib.Core.stt_ghost
           U_zero
           Prims.unit
           (Pulse.Lib.Core.emp_inames Dummy_value)
           (Pulse.Lib.Core.on @x3 @x2)
           (Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 @x4 @x2))))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_98df6b662e2a6f23d0631625934df29a.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Send.fsti(30,4-30,96); use=Pulse.Lib.Send.fsti(30,4-30,96)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 Pulse.Lib.Loc.loc_id) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_98df6b662e2a6f23d0631625934df29a.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_98df6b662e2a6f23d0631625934df29a @x1 @x2)))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_98df6b662e2a6f23d0631625934df29a))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_98df6b662e2a6f23d0631625934df29a))
; Equation for Pulse.Lib.Core.emp_inames
;;; Fact-ids: Name Pulse.Lib.Core.emp_inames; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(182,4-182,14); use=Pulse.Lib.Core.fsti(182,4-182,14)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Lib.Core.fsti(182,4-182,14); use=Pulse.Lib.Core.fsti(182,4-182,14)
     (Pulse.Lib.Core.emp_inames @u0)
     (FStar.GhostSet.empty U_zero Pulse.Lib.Core.iname))
    :pattern
     (;; def=Pulse.Lib.Core.fsti(182,4-182,14); use=Pulse.Lib.Core.fsti(182,4-182,14)
      (Pulse.Lib.Core.emp_inames @u0))
    :qid equation_Pulse.Lib.Core.emp_inames))
  :named equation_Pulse.Lib.Core.emp_inames))
; Equation for Pulse.Lib.Core.inames
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (= Pulse.Lib.Core.inames (FStar.GhostSet.set U_zero Pulse.Lib.Core.iname))
  :named equation_Pulse.Lib.Core.inames))
; Equation for Pulse.Lib.Send.is_send_across
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(29,5-29,19); use=Pulse.Lib.Send.fsti(29,5-29,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Send.is_send_across @x0 @x1 @x2)
     (Tm_arrow_98df6b662e2a6f23d0631625934df29a @x1 @x2))
    :pattern ((Pulse.Lib.Send.is_send_across @x0 @x1 @x2))
    :qid equation_Pulse.Lib.Send.is_send_across))
  :named equation_Pulse.Lib.Send.is_send_across))
; Equation for Pulse.Lib.Send.placeless
;;; Fact-ids: Name Pulse.Lib.Send.placeless; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(35,5-35,14); use=Pulse.Lib.Send.fsti(35,5-35,14)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Send.placeless @x0)
     (Pulse.Lib.Send.is_send_across Prims.unit Pulse.Lib.Send.anywhere@tok @x0))
    :pattern ((Pulse.Lib.Send.placeless @x0))
    :qid equation_Pulse.Lib.Send.placeless))
  :named equation_Pulse.Lib.Send.placeless))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.iname; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.iname (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Core.iname))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.inames (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Core.inames))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Loc.loc_id))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Send.anywhere; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(32,16-32,24); use=Pulse.Lib.Send.fsti(32,16-32,24)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Pulse.Lib.Send.anywhere@tok Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942))
     ;; def=Pulse.Lib.Send.fsti(32,16-32,24); use=Pulse.Lib.Send.fsti(32,16-32,24)
     (forall ((@x1 Term))
      (! (= (ApplyTT Pulse.Lib.Send.anywhere@tok @x1) (Pulse.Lib.Send.anywhere @x1))
       :pattern ((Pulse.Lib.Send.anywhere @x1))
       :qid function_token_typing_Pulse.Lib.Send.anywhere.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.Send.anywhere@tok))
    :qid function_token_typing_Pulse.Lib.Send.anywhere))
  :named function_token_typing_Pulse.Lib.Send.anywhere))
; haseq for Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.snapshot'; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=PulseCore.Preorder.fst(94,41-217,58); use=PulseCore.Preorder.fst(94,41-220,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1))))
    :qid haseqTm_refine_1dd25fd11f9b3fab4326e254ea2244b9))
  :named haseqTm_refine_1dd25fd11f9b3fab4326e254ea2244b9))
; haseq for Tm_refine_f8054487d11620960cfe08a12ee2a7a5
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Loc.loc_id)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x0 @x1))))
    :qid haseqTm_refine_f8054487d11620960cfe08a12ee2a7a5))
  :named haseqTm_refine_f8054487d11620960cfe08a12ee2a7a5))
; interpretation_Tm_abs_6b0d3131f9740ad5a829840d5a606bb9
;;; Fact-ids: Name Pulse.Lib.Core.ghost_impersonate_core; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(565,43-565,52); use=Pulse.Lib.Core.fsti(565,43-565,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (ApplyTT (Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 @x1 @x2) @x0) (Pulse.Lib.Core.on @x1 @x2))
    :pattern ((ApplyTT (Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_6b0d3131f9740ad5a829840d5a606bb9))
  :named interpretation_Tm_abs_6b0d3131f9740ad5a829840d5a606bb9))
; interpretation_Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.snapshot'; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-47,54); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-47,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df @x1 @x2 @x3 @x4) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.GhostPCMReference.pts_to
       U_zero
       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x1 @x2)
       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x1 @x2)
       @x3
       (FStar.Pervasives.Native.Mktuple2
        U_zero
        U_zero
        (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
        (PulseCore.Preorder.hist U_zero @x1 @x2)
        (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
        @x0))
      (Pulse.Lib.Core.pure
       (Prims.l_and
        (Prims.b2t (Prims.uu___is_Cons U_zero @x1 @x0))
        (Prims.eq2 U_zero @x1 (PulseCore.Preorder.curval U_zero @x1 @x2 @x0) @x4)))))
    :pattern ((ApplyTT (Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df @x1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df))
  :named interpretation_Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df))
; kinding_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(29,22-29,41); use=Pulse.Lib.Send.fsti(29,35-29,46)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e))
  :named kinding_Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e))
; kinding_Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942
;;; Fact-ids: Name Pulse.Lib.Send.anywhere; Namespace Pulse.Lib.Send
(assert
 (! (HasType Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942 (Tm_type U_zero))
  :named kinding_Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942))
; kinding_Tm_arrow_98df6b662e2a6f23d0631625934df29a
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,4-30,96); use=Pulse.Lib.Send.fsti(30,4-30,96)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_98df6b662e2a6f23d0631625934df29a @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_98df6b662e2a6f23d0631625934df29a @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_98df6b662e2a6f23d0631625934df29a))
  :named kinding_Tm_arrow_98df6b662e2a6f23d0631625934df29a))
; kinding_Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.snapshot'; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=PulseCore.Preorder.fst(94,41-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-45,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid kinding_Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b))
  :named kinding_Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b))
; kinding_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392
;;; Fact-ids: Name Pulse.Lib.Core.loc_dup; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Tm_arrow_fe09f3fa74dd84809b56f82e01aea392
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_fe09f3fa74dd84809b56f82e01aea392))
; Lemma: FStar.GhostSet.mem_empty
;;; Fact-ids: Name FStar.GhostSet.mem_empty; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (not (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.empty @u0 @x1)))))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.empty @u0 @x1)))
    :qid lemma_FStar.GhostSet.mem_empty))
  :named lemma_FStar.GhostSet.mem_empty))
; Lemma: Pulse.Lib.Core.timeless_on
;;; Fact-ids: Name Pulse.Lib.Core.timeless_on; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Loc.loc_id)
      (HasType @x1 Pulse.Lib.Core.slprop)
      ;; def=Pulse.Lib.Core.fsti(536,14-536,24); use=Pulse.Lib.Core.fsti(536,14-536,24)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(536,14-536,24); use=Pulse.Lib.Core.fsti(536,14-536,24)
       (Pulse.Lib.Core.timeless @x1)))
     ;; def=Pulse.Lib.Core.fsti(537,13-537,30); use=Pulse.Lib.Core.fsti(537,13-537,30)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(537,13-537,30); use=Pulse.Lib.Core.fsti(537,13-537,30)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.on @x0 @x1))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.on @x0 @x1)))
    :qid lemma_Pulse.Lib.Core.timeless_on))
  :named lemma_Pulse.Lib.Core.timeless_on))
; Lemma: Pulse.Lib.Pervasives.inames_ext
;;; Fact-ids: Name Pulse.Lib.Pervasives.inames_ext; Namespace Pulse.Lib.Pervasives
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Core.inames)
      (HasType @x1 Pulse.Lib.Core.inames)
      ;; def=Pulse.Lib.Pervasives.fst(55,20-55,64); use=Pulse.Lib.Pervasives.fst(55,20-55,64)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Pulse.Lib.Core.iname)
         ;; def=Pulse.Lib.Pervasives.fst(55,30-55,64); use=Pulse.Lib.Pervasives.fst(55,30-55,64)
         (iff
          ;; def=Pulse.Lib.Pervasives.fst(55,30-55,44); use=Pulse.Lib.Pervasives.fst(55,30-55,44)
          (BoxBool_proj_0 (FStar.GhostSet.mem U_zero Pulse.Lib.Core.iname @x2 @x0))
          ;; def=Pulse.Lib.Pervasives.fst(55,50-55,64); use=Pulse.Lib.Pervasives.fst(55,50-55,64)
          (BoxBool_proj_0 (FStar.GhostSet.mem U_zero Pulse.Lib.Core.iname @x2 @x1))))
        :qid lemma_Pulse.Lib.Pervasives.inames_ext.1)))
     ;; def=Pulse.Lib.Pervasives.fst(56,19-56,29); use=Pulse.Lib.Pervasives.fst(56,19-56,29)
     (= @x0 @x1))
    :pattern ((Prims.eq2 U_zero Pulse.Lib.Core.inames @x0 @x1))
    :qid lemma_Pulse.Lib.Pervasives.inames_ext))
  :named lemma_Pulse.Lib.Pervasives.inames_ext))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.snapshot'; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=PulseCore.Preorder.fst(94,41-217,58); use=PulseCore.Preorder.fst(94,41-220,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
      (Valid
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
       (PulseCore.Preorder.qhistory U_zero @x2 @x3 @x1))
      ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(220,45-220,50)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9))
  :named refinement_interpretation_Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Loc.loc_id)
      ;; def=Pulse.Lib.Send.fsti(30,26-30,37); use=Pulse.Lib.Send.fsti(30,26-30,37)
      (= (ApplyTT @x2 @x3) (ApplyTT @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f8054487d11620960cfe08a12ee2a7a5))
  :named refinement_interpretation_Tm_refine_f8054487d11620960cfe08a12ee2a7a5))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.snapshot'; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=PulseCore.Preorder.fst(94,41-217,58); use=PulseCore.Preorder.fst(94,41-220,50)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9))
  :named refinement_kinding_Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f8054487d11620960cfe08a12ee2a7a5 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f8054487d11620960cfe08a12ee2a7a5))
  :named refinement_kinding_Tm_refine_f8054487d11620960cfe08a12ee2a7a5))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Send.anywhere; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(32,16-32,24); use=Pulse.Lib.Send.fsti(32,16-32,24)
  (forall ((@x0 Term))
   (! (= (ApplyTT Pulse.Lib.Send.anywhere@tok @x0) (Pulse.Lib.Send.anywhere @x0))
    :pattern ((ApplyTT Pulse.Lib.Send.anywhere@tok @x0))
    :qid token_correspondence_Pulse.Lib.Send.anywhere))
  :named token_correspondence_Pulse.Lib.Send.anywhere))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.empty; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(30,4-30,9); use=FStar.GhostSet.fsti(30,4-30,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.GhostSet.empty @u0 @x1) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.empty @u0 @x1))
    :qid typing_FStar.GhostSet.empty))
  :named typing_FStar.GhostSet.empty))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.mem; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(27,4-27,7); use=FStar.GhostSet.fsti(27,4-27,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.mem @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.mem))
  :named typing_FStar.GhostSet.mem))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(21,4-21,7); use=FStar.GhostSet.fsti(21,4-21,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.GhostSet.set @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.GhostSet.set @u0 @x1))
    :qid typing_FStar.GhostSet.set))
  :named typing_FStar.GhostSet.set))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.emp_inames; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(182,4-182,14); use=Pulse.Lib.Core.fsti(182,4-182,14)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.Core.emp_inames @u0) Pulse.Lib.Core.inames)
    :pattern ((Pulse.Lib.Core.emp_inames @u0))
    :qid typing_Pulse.Lib.Core.emp_inames))
  :named typing_Pulse.Lib.Core.emp_inames))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.iname; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.iname (Tm_type U_zero)) :named typing_Pulse.Lib.Core.iname))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.inames (Tm_type U_zero)) :named typing_Pulse.Lib.Core.inames))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.on; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(530,4-530,6); use=Pulse.Lib.Core.fsti(530,4-530,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Loc.loc_id) (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Core.on @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.on @x0 @x1))
    :qid typing_Pulse.Lib.Core.on))
  :named typing_Pulse.Lib.Core.on))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.stt_ghost; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(456,4-456,13); use=Pulse.Lib.Core.fsti(456,4-456,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Pulse.Lib.Core.inames)
      (HasType @x3 Pulse.Lib.Core.slprop)
      (HasType @x4 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0)))
     (HasType
      (Pulse.Lib.Core.stt_ghost @u0 @x1 @x2 @x3 @x4)
      (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))) @u0))))
    :pattern ((Pulse.Lib.Core.stt_ghost @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.Core.stt_ghost))
  :named typing_Pulse.Lib.Core.stt_ghost))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.pts_to_placeless; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(51,13-51,29); use=Pulse.Lib.GhostPCMReference.fsti(51,13-51,29)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 (Pulse.Lib.GhostPCMReference.gref @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType
      (Pulse.Lib.GhostPCMReference.pts_to_placeless @u0 @x1 @x2 @x3 @x4)
      (Pulse.Lib.Send.placeless (Pulse.Lib.GhostPCMReference.pts_to @u0 @x1 @x2 @x3 @x4))))
    :pattern ((Pulse.Lib.GhostPCMReference.pts_to_placeless @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.GhostPCMReference.pts_to_placeless))
  :named typing_Pulse.Lib.GhostPCMReference.pts_to_placeless))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero)) :named typing_Pulse.Lib.Loc.loc_id))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Send.anywhere; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(32,16-32,24); use=Pulse.Lib.Send.fsti(32,16-32,24)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Pulse.Lib.Loc.loc_id) (HasType (Pulse.Lib.Send.anywhere @x0) Prims.unit))
    :pattern ((Pulse.Lib.Send.anywhere @x0))
    :qid typing_Pulse.Lib.Send.anywhere))
  :named typing_Pulse.Lib.Send.anywhere))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Send.is_send_across; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(29,5-29,19); use=Pulse.Lib.Send.fsti(29,5-29,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (Tm_arrow_0e6e756fb7a1bee4e2c0adcedf10a64e @x0))
      (HasType @x2 Pulse.Lib.Core.slprop))
     (HasType
      (Pulse.Lib.Send.is_send_across @x0 @x1 @x2)
      (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :pattern ((Pulse.Lib.Send.is_send_across @x0 @x1 @x2))
    :qid typing_Pulse.Lib.Send.is_send_across))
  :named typing_Pulse.Lib.Send.is_send_across))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Send.placeless; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(35,5-35,14); use=Pulse.Lib.Send.fsti(35,5-35,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Core.slprop)
     (HasType
      (Pulse.Lib.Send.placeless @x0)
      (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :pattern ((Pulse.Lib.Send.placeless @x0))
    :qid typing_Pulse.Lib.Send.placeless))
  :named typing_Pulse.Lib.Send.placeless))
; typing_Tm_abs_6b0d3131f9740ad5a829840d5a606bb9
;;; Fact-ids: Name Pulse.Lib.Core.ghost_impersonate_core; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(565,43-565,52); use=Pulse.Lib.Core.fsti(565,43-565,52)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 @x0 @x1)
     Tm_arrow_fe09f3fa74dd84809b56f82e01aea392)
    :pattern ((Tm_abs_6b0d3131f9740ad5a829840d5a606bb9 @x0 @x1))
    :qid typing_Tm_abs_6b0d3131f9740ad5a829840d5a606bb9))
  :named typing_Tm_abs_6b0d3131f9740ad5a829840d5a606bb9))
; typing_Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.snapshot'; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-47,54); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-47,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df @x0 @x1 @x2 @x3)
     (Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b @x0 @x1))
    :pattern ((Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df @x0 @x1 @x2 @x3))
    :qid typing_Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df))
  :named typing_Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df))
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











; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (v: t).
;   (* - Could not prove post-condition *)
;   (forall (h: l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}).
;       (* - Could not prove post-condition *)
;       (PulseCore.Preorder.qhistory p h /\ Cons? h ==> PulseCore.Preorder.qhistory p h) /\
;       (forall (any_result: l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}).
;           h == any_result ==>
;           (forall (any_result:
;               FStar.Pervasives.Native.option PulseCore.FractionalPermission.perm &
;               PulseCore.Preorder.hist p).
;               (FStar.Pervasives.Native.None, h) == any_result ==>
;               (forall (any_result: Pulse.Lib.Core.slprop).
;                   Pulse.Lib.GhostPCMReference.pts_to r (FStar.Pervasives.Native.None, h) ==
;                   any_result ==>
;                   Cons? h ==>
;                   PulseCore.Preorder.qhistory p h /\ Cons? h ==>
;                   PulseCore.Preorder.qhistory p h /\ Cons? h)))) /\
;   (forall (any_result:
;       (_: l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l} -> Pulse.Lib.Core.slprop)).
;       (fun h ->
;           Pulse.Lib.GhostPCMReference.pts_to r (FStar.Pervasives.Native.None, h) **
;           Pulse.Lib.Core.pure (Cons? h /\ PulseCore.Preorder.curval h == v)) ==
;       any_result ==>
;       (forall (x: l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}).
;           (* - Could not prove post-condition *)
;           (PulseCore.Preorder.qhistory p x /\ Cons? x ==> PulseCore.Preorder.qhistory p x) /\
;           (forall (any_result: l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}).
;               x == any_result ==>
;               (forall (any_result:
;                   FStar.Pervasives.Native.option PulseCore.FractionalPermission.perm &
;                   PulseCore.Preorder.hist p).
;                   (FStar.Pervasives.Native.None, x) == any_result ==>
;                   (forall (any_result: Pulse.Lib.Core.slprop).
;                       Pulse.Lib.GhostPCMReference.pts_to r (FStar.Pervasives.Native.None, x) ==
;                       any_result ==>
;                       (Cons? x ==>
;                         PulseCore.Preorder.qhistory p x /\ Cons? x ==>
;                         PulseCore.Preorder.qhistory p x /\ Cons? x) /\
;                       (forall (any_result: Prims.prop).
;                           Cons? x /\ (PulseCore.Preorder.curval x == v) == any_result ==>
;                           (forall (any_result: Pulse.Lib.Core.slprop).
;                               Pulse.Lib.Core.pure (Cons? x /\ PulseCore.Preorder.curval x == v) ==
;                               any_result ==>
;                               (PulseCore.Preorder.qhistory p x /\ Cons? x ==>
;                                 PulseCore.Preorder.qhistory p x) /\
;                               (forall (any_result:
;                                   l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}).
;                                   x == any_result ==>
;                                   (forall (any_result:
;                                       FStar.Pervasives.Native.option PulseCore.FractionalPermission.perm
;                                        &
;                                       PulseCore.Preorder.hist p).
;                                       (FStar.Pervasives.Native.None, x) == any_result ==>
;                                       (forall (any_result:
;                                           Pulse.Lib.Send.placeless (Pulse.Lib.GhostPCMReference.pts_to
;                                                 r
;                                                 (FStar.Pervasives.Native.None,
;                                                 x))).
;                                           Pulse.Lib.GhostPCMReference.pts_to_placeless r
;                                             (FStar.Pervasives.Native.None,
;                                             x) ==
;                                           any_result ==>
;                                           Cons? x ==>
;                                           PulseCore.Preorder.qhistory p x /\ Cons? x ==>
;                                           PulseCore.Preorder.qhistory p x /\ Cons? x))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let placeless_snapshot’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
      (and
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
          (and
           (implies
            ;; def=PulseCore.Preorder.fst(94,50-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
            (and
             ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
             (Valid
              ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
              (PulseCore.Preorder.qhistory U_zero @x0 @x1 @x4))
             ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
             (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x0 @x4)))
            ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(46,23-46,24)
            (or
             label_1
             ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
             (Valid
              ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
              (PulseCore.Preorder.qhistory U_zero @x0 @x1 @x4))))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1))
               ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
               (= @x4 @x5))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType
                   @x6
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    U_zero
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist U_zero @x0 @x1)))
                  ;; def=Pulse.Lib.GhostPCMReference.fsti(48,5-48,6); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                  (=
                   (FStar.Pervasives.Native.Mktuple2
                    U_zero
                    U_zero
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist U_zero @x0 @x1)
                    (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
                    @x4)
                   @x6))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 Pulse.Lib.Core.slprop)
                     ;; def=Pulse.Lib.Core.fsti(87,12-87,13); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                     (=
                      (Pulse.Lib.GhostPCMReference.pts_to
                       U_zero
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
                       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
                       @x2
                       (FStar.Pervasives.Native.Mktuple2
                        U_zero
                        U_zero
                        (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                        (PulseCore.Preorder.hist U_zero @x0 @x1)
                        (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
                        @x4))
                      @x7)
                     ;; def=Pulse.Lib.MonotonicGhostRef.fst(47,10-47,17); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                     (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x0 @x4))
                     ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                     (Valid
                      ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                      (PulseCore.Preorder.qhistory U_zero @x0 @x1 @x4))
                     ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                     (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x0 @x4)))
                    ;; def=PulseCore.Preorder.fst(94,50-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                    (and
                     ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(47,47-47,48)
                     (or
                      label_2
                      ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                      (Valid
                       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                       (PulseCore.Preorder.qhistory U_zero @x0 @x1 @x4)))
                     ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(47,47-47,48)
                     (or
                      label_3
                      ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x0 @x4)))))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Tm_arrow_f9d4d634de4b0d8051e56c3cbc701b0b @x0 @x1))
           ;; def=Pulse.Lib.Send.fsti(152,34-152,35); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
           (= (Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df @x0 @x1 @x2 @x3) @x4))
          ;; def=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1))
             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
             (and
              (implies
               ;; def=PulseCore.Preorder.fst(94,50-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
               (and
                ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                (Valid
                 ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                 (PulseCore.Preorder.qhistory U_zero @x0 @x1 @x5))
                ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x0 @x5)))
               ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.Send.fsti(152,76-152,77)
               (or
                label_4
                ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                (Valid
                 ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                 (PulseCore.Preorder.qhistory U_zero @x0 @x1 @x5))))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1))
                  ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                  (= @x5 @x6))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType
                      @x7
                      (FStar.Pervasives.Native.tuple2
                       U_zero
                       U_zero
                       (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                       (PulseCore.Preorder.hist U_zero @x0 @x1)))
                     ;; def=Pulse.Lib.GhostPCMReference.fsti(48,5-48,6); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                     (=
                      (FStar.Pervasives.Native.Mktuple2
                       U_zero
                       U_zero
                       (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                       (PulseCore.Preorder.hist U_zero @x0 @x1)
                       (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
                       @x5)
                      @x7))
                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType @x8 Pulse.Lib.Core.slprop)
                        ;; def=Pulse.Lib.Send.fsti(147,29-147,30); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                        (=
                         (Pulse.Lib.GhostPCMReference.pts_to
                          U_zero
                          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
                          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
                          @x2
                          (FStar.Pervasives.Native.Mktuple2
                           U_zero
                           U_zero
                           (FStar.Pervasives.Native.option
                            U_zero
                            PulseCore.FractionalPermission.perm)
                           (PulseCore.Preorder.hist U_zero @x0 @x1)
                           (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
                           @x5))
                         @x8))
                       ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                       (and
                        (implies
                         (and
                          ;; def=Pulse.Lib.MonotonicGhostRef.fst(47,10-47,17); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                          (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x0 @x5))
                          ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                          (Valid
                           ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                           (PulseCore.Preorder.qhistory U_zero @x0 @x1 @x5))
                          ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                          (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x0 @x5)))
                         ;; def=PulseCore.Preorder.fst(94,50-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                         (and
                          ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.Send.fsti(152,76-152,77)
                          (or
                           label_5
                           ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                           (Valid
                            ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                            (PulseCore.Preorder.qhistory U_zero @x0 @x1 @x5)))
                          ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.Send.fsti(152,76-152,77)
                          (or
                           label_6
                           ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                           (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x0 @x5)))))
                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                        (forall ((@x9 Term))
                         (! (implies
                           (and
                            (HasType @x9 Prims.prop)
                            ;; def=Pulse.Lib.Core.fsti(81,10-81,11); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                            (=
                             (Prims.l_and
                              (Prims.b2t (Prims.uu___is_Cons U_zero @x0 @x5))
                              (Prims.eq2
                               U_zero
                               @x0
                               (PulseCore.Preorder.curval U_zero @x0 @x1 @x5)
                               @x3))
                             @x9))
                           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                           (forall ((@x10 Term))
                            (! (implies
                              (and
                               (HasType @x10 Pulse.Lib.Core.slprop)
                               ;; def=Pulse.Lib.Send.fsti(147,31-147,32); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                               (=
                                (Pulse.Lib.Core.pure
                                 (Prims.l_and
                                  (Prims.b2t (Prims.uu___is_Cons U_zero @x0 @x5))
                                  (Prims.eq2
                                   U_zero
                                   @x0
                                   (PulseCore.Preorder.curval U_zero @x0 @x1 @x5)
                                   @x3)))
                                @x10))
                              ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                              (and
                               (implies
                                ;; def=PulseCore.Preorder.fst(94,50-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                                (and
                                 ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                                 (Valid
                                  ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                                  (PulseCore.Preorder.qhistory U_zero @x0 @x1 @x5))
                                 ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                                 (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x0 @x5)))
                                ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.Send.fsti(152,76-152,77)
                                (or
                                 label_7
                                 ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                                 (Valid
                                  ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                                  (PulseCore.Preorder.qhistory U_zero @x0 @x1 @x5))))
                               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                               (forall ((@x11 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x11
                                    (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1))
                                   ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                                   (= @x5 @x11))
                                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                                  (forall ((@x12 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x12
                                       (FStar.Pervasives.Native.tuple2
                                        U_zero
                                        U_zero
                                        (FStar.Pervasives.Native.option
                                         U_zero
                                         PulseCore.FractionalPermission.perm)
                                        (PulseCore.Preorder.hist U_zero @x0 @x1)))
                                      ;; def=Pulse.Lib.GhostPCMReference.fsti(55,5-55,6); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                                      (=
                                       (FStar.Pervasives.Native.Mktuple2
                                        U_zero
                                        U_zero
                                        (FStar.Pervasives.Native.option
                                         U_zero
                                         PulseCore.FractionalPermission.perm)
                                        (PulseCore.Preorder.hist U_zero @x0 @x1)
                                        (FStar.Pervasives.Native.None
                                         U_zero
                                         PulseCore.FractionalPermission.perm)
                                        @x5)
                                       @x12))
                                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                                     (forall ((@x13 Term))
                                      (! (implies
                                        (and
                                         (HasType
                                          @x13
                                          (Pulse.Lib.Send.placeless
                                           (Pulse.Lib.GhostPCMReference.pts_to
                                            U_zero
                                            (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier
                                             U_zero
                                             @x0
                                             @x1)
                                            (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
                                            @x2
                                            (FStar.Pervasives.Native.Mktuple2
                                             U_zero
                                             U_zero
                                             (FStar.Pervasives.Native.option
                                              U_zero
                                              PulseCore.FractionalPermission.perm)
                                             (PulseCore.Preorder.hist U_zero @x0 @x1)
                                             (FStar.Pervasives.Native.None
                                              U_zero
                                              PulseCore.FractionalPermission.perm)
                                             @x5))))
                                         ;; def=Pulse.Lib.Send.fsti(147,44-147,56); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                                         (=
                                          (Pulse.Lib.GhostPCMReference.pts_to_placeless
                                           U_zero
                                           (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier
                                            U_zero
                                            @x0
                                            @x1)
                                           (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
                                           @x2
                                           (FStar.Pervasives.Native.Mktuple2
                                            U_zero
                                            U_zero
                                            (FStar.Pervasives.Native.option
                                             U_zero
                                             PulseCore.FractionalPermission.perm)
                                            (PulseCore.Preorder.hist U_zero @x0 @x1)
                                            (FStar.Pervasives.Native.None
                                             U_zero
                                             PulseCore.FractionalPermission.perm)
                                            @x5))
                                          @x13)
                                         ;; def=Pulse.Lib.MonotonicGhostRef.fst(47,10-47,17); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                                         (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x0 @x5))
                                         ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                                         (Valid
                                          ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                                          (PulseCore.Preorder.qhistory U_zero @x0 @x1 @x5))
                                         ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                                         (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x0 @x5)))
                                        ;; def=PulseCore.Preorder.fst(94,50-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                                        (and
                                         ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.Send.fsti(152,76-152,77)
                                         (or
                                          label_8
                                          ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                                          (Valid
                                           ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                                           (PulseCore.Preorder.qhistory U_zero @x0 @x1 @x5)))
                                         ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.Send.fsti(152,76-152,77)
                                         (or
                                          label_9
                                          ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(49,29-49,54)
                                          (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x0 @x5)))))
                                       :qid @query.14)))
                                    :qid @query.13)))
                                 :qid @query.12))))
                             :qid @query.11)))
                          :qid @query.10))))
                      :qid @query.9)))
                   :qid @query.8)))
                :qid @query.7))))
            :qid @query.6)))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.placeless_snapshot, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.MonotonicGhostRef.snapshot (Term Term Term Term) Term)
(declare-fun Pulse.Lib.MonotonicGhostRef.snapshot_ (Term Term Term Term) Term)
; Equation for Pulse.Lib.MonotonicGhostRef.snapshot'
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.snapshot'; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(40,4-40,13); use=Pulse.Lib.MonotonicGhostRef.fst(40,4-40,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.MonotonicGhostRef.snapshot_ @x0 @x1 @x2 @x3)
     (Pulse.Lib.Core.op_exists_Star
      U_zero
      (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)
      (Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df @x0 @x1 @x2 @x3)))
    :pattern ((Pulse.Lib.MonotonicGhostRef.snapshot_ @x0 @x1 @x2 @x3))
    :qid defn_equation_Pulse.Lib.MonotonicGhostRef.snapshot_))
  :named defn_equation_Pulse.Lib.MonotonicGhostRef.snapshot_))
; Equation for Pulse.Lib.MonotonicGhostRef.snapshot
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.snapshot; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(48,4-48,12); use=Pulse.Lib.MonotonicGhostRef.fst(48,4-48,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.MonotonicGhostRef.snapshot @x0 @x1 @x2 @x3)
     (Pulse.Lib.MonotonicGhostRef.snapshot_ @x0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.MonotonicGhostRef.snapshot @x0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.MonotonicGhostRef.snapshot))
  :named equation_Pulse.Lib.MonotonicGhostRef.snapshot))
; Equation for Pulse.Lib.MonotonicGhostRef.snapshot'
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.snapshot'; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(40,4-40,13); use=Pulse.Lib.MonotonicGhostRef.fst(40,4-40,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (Pulse.Lib.MonotonicGhostRef.snapshot_ @x0 @x1 @x2 @x3))
     ;; def=Pulse.Lib.MonotonicGhostRef.fst(45,2-47,54); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-47,54)
     (Valid
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(45,2-47,54); use=Pulse.Lib.MonotonicGhostRef.fst(45,2-47,54)
      (Pulse.Lib.Core.op_exists_Star
       U_zero
       (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)
       (Tm_abs_6ccf1b481ec570f45ab112b2b36aa1df @x0 @x1 @x2 @x3))))
    :pattern ((Pulse.Lib.MonotonicGhostRef.snapshot_ @x0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.MonotonicGhostRef.snapshot_))
  :named equation_Pulse.Lib.MonotonicGhostRef.snapshot_))
; free var typing
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.snapshot; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(48,4-48,12); use=Pulse.Lib.MonotonicGhostRef.fst(48,4-48,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
      (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
      (HasType @x3 @x0))
     (HasType (Pulse.Lib.MonotonicGhostRef.snapshot @x0 @x1 @x2 @x3) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.MonotonicGhostRef.snapshot @x0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.MonotonicGhostRef.snapshot))
  :named typing_Pulse.Lib.MonotonicGhostRef.snapshot))
; free var typing
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.snapshot'; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(40,4-40,13); use=Pulse.Lib.MonotonicGhostRef.fst(40,4-40,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
      (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
      (HasType @x3 @x0))
     (HasType (Pulse.Lib.MonotonicGhostRef.snapshot_ @x0 @x1 @x2 @x3) Pulse.Lib.Core.timeless_slprop))
    :pattern ((Pulse.Lib.MonotonicGhostRef.snapshot_ @x0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.MonotonicGhostRef.snapshot_))
  :named typing_Pulse.Lib.MonotonicGhostRef.snapshot_))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (v: t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Core.timeless (Pulse.Lib.MonotonicGhostRef.snapshot r v) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let snapshot_is_timeless’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.MonotonicGhostRef.fst(50,70-50,72)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=Pulse.Lib.MonotonicGhostRef.fsti(38,8-38,33); use=Pulse.Lib.MonotonicGhostRef.fst(50,70-50,72)
              (or
               label_2
               ;; def=Pulse.Lib.MonotonicGhostRef.fsti(38,8-38,33); use=Pulse.Lib.MonotonicGhostRef.fst(50,70-50,72)
               (Valid
                ;; def=Pulse.Lib.MonotonicGhostRef.fsti(38,8-38,33); use=Pulse.Lib.MonotonicGhostRef.fst(50,70-50,72)
                (Pulse.Lib.Core.timeless (Pulse.Lib.MonotonicGhostRef.snapshot @x0 @x1 @x2 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.MonotonicGhostRef.fst(50,70-50,72)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.MonotonicGhostRef.fst(50,70-50,72)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.MonotonicGhostRef.fst(50,70-50,72)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.MonotonicGhostRef.fst(50,70-50,72)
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.snapshot_is_timeless, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___74 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type) (p: FStar.Preorder.preorder t) (v: t).
;   (* - Could not prove post-condition *) PulseCore.Preorder.qhistory p [v]
; Context: While encoding a query
; While typechecking the top-level declaration ‘let full’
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
       (HasType @x0 (Tm_type uu___74))
       (HasType @x1 (FStar.Preorder.preorder uu___74 @x0))
       (HasType @x2 @x0))
      ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(52,14-52,17)
      (or
       label_1
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(52,14-52,17)
       (Valid
        ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(52,14-52,17)
        (PulseCore.Preorder.qhistory
         uu___74
         @x0
         @x1
         (Prims.Cons uu___74 @x0 @x2 (Prims.Nil uu___74 @x0))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.full, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine@tok (Universe) Term)
(declare-fun Pulse.Lib.MonotonicGhostRef.full (Universe Term Term Term) Term)
; projectee: pcm a -> _: a -> Prims.prop
(declare-fun Tm_arrow_332060865f066facd747a5d9fce4066e (Universe) Term)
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
;;; Fact-ids: Name PulseCore.Preorder.induces_preorder; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_12c4531de274dc7bb11068ec0d91e169))
  :named @kick_partial_app_12c4531de274dc7bb11068ec0d91e169))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.mk_frame_preserving_upd; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_402f71de05a4b53d06eac9ce63d5aaad))
  :named @kick_partial_app_402f71de05a4b53d06eac9ce63d5aaad))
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
; Equation for Pulse.Lib.MonotonicGhostRef.full
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.full; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(51,4-51,8); use=Pulse.Lib.MonotonicGhostRef.fst(51,4-51,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.MonotonicGhostRef.full @u0 @x1 @x2 @x3)
     (FStar.Pervasives.Native.Mktuple2
      U_zero
      @u0
      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
      (PulseCore.Preorder.hist @u0 @x1 @x2)
      (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm (BoxReal 1.0))
      (Prims.Cons @u0 @x1 @x3 (Prims.Nil @u0 @x1))))
    :pattern ((Pulse.Lib.MonotonicGhostRef.full @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.MonotonicGhostRef.full))
  :named equation_Pulse.Lib.MonotonicGhostRef.full))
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
;;; Fact-ids: Name Pulse.Lib.MonotonicGhostRef.full; Namespace Pulse.Lib.MonotonicGhostRef
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(51,4-51,8); use=Pulse.Lib.MonotonicGhostRef.fst(51,4-51,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 @x1))
     (HasType
      (Pulse.Lib.MonotonicGhostRef.full @u0 @x1 @x2 @x3)
      (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2)))
    :pattern ((Pulse.Lib.MonotonicGhostRef.full @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.MonotonicGhostRef.full))
  :named typing_Pulse.Lib.MonotonicGhostRef.full))
(push) ;; push{1
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_f4cce42159f052bd4bd4cd71869e82e1))
  :named @kick_partial_app_f4cce42159f052bd4bd4cd71869e82e1))
; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (v: t).
;   (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p).refine (Pulse.Lib.MonotonicGhostRef.full v)
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(59,10-59,15): core_check_term_at_type
; @Pulse.Lib.MonotonicGhostRef.fst(59,10-59,42): st
; @Pulse.Lib.MonotonicGhostRef.fst(59,10-59,42): Tm_ST
; @Pulse.Lib.MonotonicGhostRef.fst(58,1-61,3): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(58,1-61,3): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(58,1-61,3): check_tot_bind
; @Pulse.Lib.MonotonicGhostRef.fst(58,1-61,3): Tm_TotBind
; @Pulse.Lib.MonotonicGhostRef.fst(58,1-61,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.alloc] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 @x0))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(70,13-70,19); use=Pulse.Lib.MonotonicGhostRef.fst(59,10-59,15)
      (or
       label_1
       ;; def=Pulse.Lib.GhostPCMReference.fsti(70,13-70,19); use=Pulse.Lib.MonotonicGhostRef.fst(59,10-59,15)
       (Valid
        ;; def=Pulse.Lib.GhostPCMReference.fsti(70,13-70,19); use=Pulse.Lib.MonotonicGhostRef.fst(59,10-59,15)
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm__item__refine@tok U_zero)
           (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1))
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1))
         (Pulse.Lib.MonotonicGhostRef.full U_zero @x0 @x1 @x2)))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.alloc, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (v: t)
;   (r: Pulse.Lib.GhostPCMReference.gref (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)).
;   Pulse.Lib.MonotonicGhostRef.pts_to_pred 1.0R v [v]
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(60,2-60,25): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(60,2-60,25): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(58,1-61,3): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(58,1-61,3): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(58,1-61,3): check_tot_bind
; @Pulse.Lib.MonotonicGhostRef.fst(58,1-61,3): Tm_TotBind
; @Pulse.Lib.MonotonicGhostRef.fst(58,1-61,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.alloc] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 @x0)
       (HasType
        @x3
        (Pulse.Lib.GhostPCMReference.gref
         U_zero
         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1))))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-60,24); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-60,24)
      (or
       label_1
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-60,24); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-60,24)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-60,24); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-60,24)
        (Pulse.Lib.MonotonicGhostRef.pts_to_pred
         U_zero
         @x0
         @x1
         (BoxReal 1.0)
         @x2
         (Prims.Cons U_zero @x0 @x2 (Prims.Nil U_zero @x0))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.alloc, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (v: t)
;   (r: Pulse.Lib.GhostPCMReference.gref (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)).
;   PulseCore.Preorder.qhistory p [v] /\ Cons? [v]
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(32,4-33,28): core_check_term
; @Pulse.Lib.MonotonicGhostRef.fst(32,4-33,28): check_intro_exists
; @Pulse.Lib.MonotonicGhostRef.fst(60,2-60,25): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(60,2-60,25): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(58,1-61,3): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(58,1-61,3): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(58,1-61,3): check_tot_bind
; @Pulse.Lib.MonotonicGhostRef.fst(58,1-61,3): Tm_TotBind
; @Pulse.Lib.MonotonicGhostRef.fst(58,1-61,3): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.alloc] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 @x0)
       (HasType
        @x3
        (Pulse.Lib.GhostPCMReference.gref
         U_zero
         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1))))
      ;; def=PulseCore.Preorder.fst(94,50-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(20,14-20,38)
      (and
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
       (or
        label_1
        ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
        (Valid
         ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
         (PulseCore.Preorder.qhistory
          U_zero
          @x0
          @x1
          (Prims.Cons U_zero @x0 @x2 (Prims.Nil U_zero @x0)))))
       ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(20,14-20,38)
       (or
        label_2
        ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(20,14-20,38)
        (BoxBool_proj_0
         (Prims.uu___is_Cons U_zero @x0 (Prims.Cons U_zero @x0 @x2 (Prims.Nil U_zero @x0)))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.alloc, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (v: t)
;   (q: PulseCore.FractionalPermission.perm)
;   (f: PulseCore.FractionalPermission.perm)
;   (g: PulseCore.FractionalPermission.perm).
;   f +. g >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fsti(49,11-50,29): check_term_with_expected_type_and_effect
; check_slprop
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 PulseCore.FractionalPermission.perm))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x5 @x6) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (p: FStar.Preorder.preorder t).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (r: Pulse.Lib.MonotonicGhostRef.mref p).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       forall (v: t).
;         (* - Subtyping check failed\n  - Expected type Type got type Type *)
;         forall (q: PulseCore.FractionalPermission.perm).
;           (* - Subtyping check failed\n  - Expected type Type got type Type *)
;           forall (f: PulseCore.FractionalPermission.perm).
;             (* - Subtyping check failed\n  - Expected type Type got type Type *)
;             forall (g: PulseCore.FractionalPermission.perm).
;               (* - Subtyping check failed\n  - Expected type PulseCore.FractionalPermission.perm got type FStar.Real.real *)
;               f +. g >. 0.0R
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.MonotonicGhostRef.share’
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
   ;; def=Pulse.Lib.MonotonicGhostRef.fsti(47,0-52,23); use=Pulse.Lib.MonotonicGhostRef.fsti(47,0-52,23)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type U_zero))
      ;; def=Pulse.Lib.MonotonicGhostRef.fsti(48,13-52,16); use=Pulse.Lib.MonotonicGhostRef.fsti(48,13-52,16)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
         ;; def=Pulse.Lib.MonotonicGhostRef.fsti(48,24-52,16); use=Pulse.Lib.MonotonicGhostRef.fsti(48,24-52,16)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
            ;; def=Pulse.Lib.MonotonicGhostRef.fsti(48,39-52,16); use=Pulse.Lib.MonotonicGhostRef.fsti(48,39-52,16)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 @x0)
               ;; def=Pulse.Lib.MonotonicGhostRef.fsti(48,51-52,16); use=Pulse.Lib.MonotonicGhostRef.fsti(48,51-52,16)
               (forall ((@x4 Term))
                (! (implies
                  (HasType @x4 PulseCore.FractionalPermission.perm)
                  ;; def=Pulse.Lib.MonotonicGhostRef.fsti(48,64-52,16); use=Pulse.Lib.MonotonicGhostRef.fsti(48,64-52,16)
                  (forall ((@x5 Term))
                   (! (implies
                     (HasType @x5 PulseCore.FractionalPermission.perm)
                     ;; def=Pulse.Lib.MonotonicGhostRef.fsti(48,64-52,16); use=Pulse.Lib.MonotonicGhostRef.fsti(48,64-52,16)
                     (forall ((@x6 Term))
                      (! (implies
                        (HasType @x6 PulseCore.FractionalPermission.perm)
                        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.MonotonicGhostRef.fsti(50,24-50,26)
                        (or
                         label_1
                         ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.MonotonicGhostRef.fsti(50,24-50,26)
                         (Valid
                          ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.MonotonicGhostRef.fsti(50,24-50,26)
                          (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x5 @x6) (BoxReal 0.0)))))
                       :qid @query.6)))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.share, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (v: t)
;   (q: PulseCore.FractionalPermission.perm)
;   (f: PulseCore.FractionalPermission.perm)
;   (g: PulseCore.FractionalPermission.perm).
;   f +. g >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(66,11-67,29): check_term_with_expected_type_and_effect
; check_slprop
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.share] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 PulseCore.FractionalPermission.perm))
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (or
       label_1
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (Valid
        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
        (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x5 @x6) (BoxReal 0.0)))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.share, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__p (Universe Term Term) Term)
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
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__p; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(70,2-70,3); use=FStar.PCM.fst(70,2-70,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2) (FStar.PCM.Mkpcm_@p @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@p))
  :named proj_equation_FStar.PCM.Mkpcm_@p))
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
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28); use=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named refinement_kinding_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28); use=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28); use=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28)
      (= @x2 (FStar.Real.op_Plus_Dot @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named refinement_interpretation_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; haseq for Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28); use=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2))))
    :qid haseqTm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named haseqTm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))




; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_d161db259564a271b053674c74f4e030))
  :named @kick_partial_app_d161db259564a271b053674c74f4e030))
; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (v: t)
;   (q: PulseCore.FractionalPermission.perm) (f: PulseCore.FractionalPermission.perm)
;   (g: PulseCore.FractionalPermission.perm) (__: Prims.squash (q == f +. g))
;   (_h8: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred q v _h8)).
;   (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p).p.composable (FStar.Pervasives.Native.Some f,
;     _h8)
;     (FStar.Pervasives.Native.Some g,
;     _h8)
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(74,11-74,20): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.MonotonicGhostRef.fst(73,2-74,70): check_rewrite
; @Pulse.Lib.MonotonicGhostRef.fst(73,2-74,70): Tm_Rewrite
; @Pulse.Lib.MonotonicGhostRef.fst(73,2-74,70): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(73,2-74,70): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(73,2-74,70): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(73,2-74,70): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(72,2-72,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(72,2-72,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(71,2-71,15): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(71,2-71,15): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(71,2-77,23): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.share] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 PulseCore.FractionalPermission.perm)
       (HasType @x7 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x4 @x5 @x6))
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x9
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x4
          @x3
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8)))))
      ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.MonotonicGhostRef.fst(74,53-74,55)
      (or
       label_1
       ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.MonotonicGhostRef.fst(74,53-74,55)
       (Valid
        ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.MonotonicGhostRef.fst(74,53-74,55)
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (FStar.PCM.__proj__Mkpcm___item__composable@tok U_zero)
            (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1))
           (FStar.PCM.__proj__Mkpcm__item__p
            U_zero
            (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
            (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x5)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8)))
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
          (PulseCore.Preorder.hist U_zero @x0 @x1)
          (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x6)
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.share, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28); use=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named refinement_kinding_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28); use=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28); use=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28)
      (= @x2 (FStar.Real.op_Plus_Dot @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named refinement_interpretation_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; haseq for Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28); use=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2))))
    :qid haseqTm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named haseqTm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))





; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_3d2609e4e622c8d5d93204e0e76e6103))
  :named @kick_partial_app_3d2609e4e622c8d5d93204e0e76e6103))
; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (v: t)
;   (q: PulseCore.FractionalPermission.perm) (f: PulseCore.FractionalPermission.perm)
;   (g: PulseCore.FractionalPermission.perm) (__: Prims.squash (q == f +. g))
;   (_h8: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred q v _h8)).
;   Pulse.Lib.GhostPCMReference.pts_to r (FStar.Pervasives.Native.Some q, _h8) ==
;   Pulse.Lib.GhostPCMReference.pts_to r
;     ((Pulse.Lib.PCM.FractionalPreorder.fp_pcm p).p.op (FStar.Pervasives.Native.Some f,
;         _h8)
;         (FStar.Pervasives.Native.Some g,
;         _h8))
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.share] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 PulseCore.FractionalPermission.perm)
       (HasType @x7 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x4 @x5 @x6))
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x9
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x4
          @x3
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8)))))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(73,11-74,20); use=Pulse.Lib.MonotonicGhostRef.fst(73,11-74,20)
      (or
       label_1
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(73,11-74,20); use=Pulse.Lib.MonotonicGhostRef.fst(73,11-74,20)
       (=
        (Pulse.Lib.GhostPCMReference.pts_to
         U_zero
         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
         @x2
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
          (PulseCore.Preorder.hist U_zero @x0 @x1)
          (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x4)
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8)))
        (Pulse.Lib.GhostPCMReference.pts_to
         U_zero
         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
         @x2
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.PCM.__proj__Mkpcm___item__op@tok U_zero)
             (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1))
            (FStar.PCM.__proj__Mkpcm__item__p
             U_zero
             (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
             (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)))
           (FStar.Pervasives.Native.Mktuple2
            U_zero
            U_zero
            (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
            (PulseCore.Preorder.hist U_zero @x0 @x1)
            (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x5)
            (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8)))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x6)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8)))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.share, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.PCM.composable (Universe Term Term Term Term) Term)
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
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28); use=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named refinement_kinding_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28); use=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28); use=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28)
      (= @x2 (FStar.Real.op_Plus_Dot @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named refinement_interpretation_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; haseq for Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28); use=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2))))
    :qid haseqTm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named haseqTm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))




; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (v: t)
;   (q: PulseCore.FractionalPermission.perm) (f: PulseCore.FractionalPermission.perm)
;   (g: PulseCore.FractionalPermission.perm) (__: Prims.squash (q == f +. g))
;   (_h8: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred q v _h8)) (__: Prims.unit).
;   FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;     (FStar.Pervasives.Native.Some f,
;     _h8)
;     (FStar.Pervasives.Native.Some g,
;     _h8)
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(75,2-75,10): core_check_term_at_type
; @Pulse.Lib.MonotonicGhostRef.fst(75,2-75,36): st
; @Pulse.Lib.MonotonicGhostRef.fst(75,2-75,36): Tm_ST
; @Pulse.Lib.MonotonicGhostRef.fst(75,2-77,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(75,2-77,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(75,2-77,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(75,2-77,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(73,2-74,70): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(73,2-74,70): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(73,2-74,70): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(73,2-74,70): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(72,2-72,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(72,2-72,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(71,2-71,15): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(71,2-71,15): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(71,2-77,23): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.share] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 PulseCore.FractionalPermission.perm)
       (HasType @x7 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x4 @x5 @x6))
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x9
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x4
          @x3
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8))))
       (HasType @x10 Prims.unit))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.MonotonicGhostRef.fst(75,5-75,10)
      (or
       label_1
       ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.MonotonicGhostRef.fst(75,5-75,10)
       (Valid
        ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.MonotonicGhostRef.fst(75,5-75,10)
        (FStar.PCM.composable
         U_zero
         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
          (PulseCore.Preorder.hist U_zero @x0 @x1)
          (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x5)
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8))
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
          (PulseCore.Preorder.hist U_zero @x0 @x1)
          (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x6)
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.share, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28); use=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named refinement_kinding_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28); use=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28); use=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28)
      (= @x2 (FStar.Real.op_Plus_Dot @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named refinement_interpretation_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; haseq for Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28); use=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2))))
    :qid haseqTm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named haseqTm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))



; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (v: t)
;   (q: PulseCore.FractionalPermission.perm) (f: PulseCore.FractionalPermission.perm)
;   (g: PulseCore.FractionalPermission.perm) (__: Prims.squash (q == f +. g))
;   (_h8: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred q v _h8)) (__: Prims.unit)
;   (__: Prims.unit).
;   Pulse.Lib.MonotonicGhostRef.pts_to_pred g v _h8
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(77,2-77,22): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(77,2-77,22): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(76,2-76,22): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(76,2-76,22): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(75,2-77,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(75,2-77,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(75,2-77,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(75,2-77,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(73,2-74,70): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(73,2-74,70): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(73,2-74,70): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(73,2-74,70): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(72,2-72,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(72,2-72,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(71,2-71,15): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(71,2-71,15): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(71,2-77,23): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.share] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 PulseCore.FractionalPermission.perm)
       (HasType @x7 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x4 @x5 @x6))
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x9
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x4
          @x3
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8))))
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-77,21); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-77,21)
      (or
       label_1
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-77,21); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-77,21)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-77,21); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-77,21)
        (Pulse.Lib.MonotonicGhostRef.pts_to_pred
         U_zero
         @x0
         @x1
         @x6
         @x3
         (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8)))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.share, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28); use=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named refinement_kinding_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28); use=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28); use=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28)
      (= @x2 (FStar.Real.op_Plus_Dot @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named refinement_interpretation_Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
; haseq for Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28); use=Pulse.Lib.MonotonicGhostRef.fst(67,17-67,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x0 @x1 @x2))))
    :qid haseqTm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))
  :named haseqTm_refine_7a254e1e5faaf27d3e9198d1c14c21ae))



; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (v: t)
;   (q: PulseCore.FractionalPermission.perm) (f: PulseCore.FractionalPermission.perm)
;   (g: PulseCore.FractionalPermission.perm) (__: Prims.squash (q == f +. g))
;   (_h8: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred q v _h8)) (__: Prims.unit)
;   (__: Prims.unit).
;   Pulse.Lib.MonotonicGhostRef.pts_to_pred f v _h8
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(76,2-76,22): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(76,2-76,22): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(75,2-77,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(75,2-77,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(75,2-77,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(75,2-77,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(73,2-74,70): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(73,2-74,70): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(73,2-74,70): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(73,2-74,70): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(72,2-72,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(72,2-72,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(71,2-71,15): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(71,2-71,15): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(71,2-77,23): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.share] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 PulseCore.FractionalPermission.perm)
       (HasType @x7 (Tm_refine_7a254e1e5faaf27d3e9198d1c14c21ae @x4 @x5 @x6))
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x9
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x4
          @x3
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8))))
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-76,21); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-76,21)
      (or
       label_1
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-76,21); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-76,21)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-76,21); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-76,21)
        (Pulse.Lib.MonotonicGhostRef.pts_to_pred
         U_zero
         @x0
         @x1
         @x5
         @x3
         (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8)))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.share, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (v: t)
;   (f: PulseCore.FractionalPermission.perm)
;   (g: PulseCore.FractionalPermission.perm)
;   (__: Prims.unit).
;   f +. g >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fsti(58,10-58,16): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.MonotonicGhostRef.fsti(54,0-58,30): post_hint_typing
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.0, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (p: FStar.Preorder.preorder t).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (r: Pulse.Lib.MonotonicGhostRef.mref p).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       forall (v: t).
;         (* - Subtyping check failed\n  - Expected type Type got type Type *)
;         forall (f: PulseCore.FractionalPermission.perm).
;           (* - Subtyping check failed\n  - Expected type Type got type Type *)
;           forall (g: PulseCore.FractionalPermission.perm) (x: Prims.unit).
;             (* - Could not prove post-condition *) f +. g >. 0.0R
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.MonotonicGhostRef.gather’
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
   ;; def=Pulse.Lib.MonotonicGhostRef.fsti(54,0-58,30); use=Pulse.Lib.MonotonicGhostRef.fsti(54,0-58,30)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type U_zero))
      ;; def=Pulse.Lib.MonotonicGhostRef.fsti(55,14-58,16); use=Pulse.Lib.MonotonicGhostRef.fsti(55,14-58,16)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
         ;; def=Pulse.Lib.MonotonicGhostRef.fsti(55,25-58,16); use=Pulse.Lib.MonotonicGhostRef.fsti(55,25-58,16)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
            ;; def=Pulse.Lib.MonotonicGhostRef.fsti(55,40-58,16); use=Pulse.Lib.MonotonicGhostRef.fsti(55,40-58,16)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 @x0)
               ;; def=Pulse.Lib.MonotonicGhostRef.fsti(55,52-58,16); use=Pulse.Lib.MonotonicGhostRef.fsti(55,52-58,16)
               (forall ((@x4 Term))
                (! (implies
                  (HasType @x4 PulseCore.FractionalPermission.perm)
                  ;; def=Pulse.Lib.MonotonicGhostRef.fsti(55,62-58,16); use=Pulse.Lib.MonotonicGhostRef.fsti(55,62-58,16)
                  (forall ((@x5 Term) (@x6 Term))
                   (! (implies
                     (and (HasType @x5 PulseCore.FractionalPermission.perm) (HasType @x6 Prims.unit))
                     ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.MonotonicGhostRef.fsti(58,23-58,25)
                     (or
                      label_1
                      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.MonotonicGhostRef.fsti(58,10-58,16)
                      (Valid
                       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.MonotonicGhostRef.fsti(58,10-58,16)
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.gather, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (v: t)
;   (f: PulseCore.FractionalPermission.perm)
;   (g: PulseCore.FractionalPermission.perm)
;   (__: Prims.unit).
;   f +. g >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(85,10-85,16): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.MonotonicGhostRef.fst(87,2-94,30): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.gather] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.gather, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)








; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_d161db259564a271b053674c74f4e030))
  :named @kick_partial_app_d161db259564a271b053674c74f4e030))
; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (v: t)
;   (f: PulseCore.FractionalPermission.perm) (g: PulseCore.FractionalPermission.perm)
;   (_h6: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred f v _h6))
;   (_h8: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred g v _h8))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;         (FStar.Pervasives.Native.Some f,
;         _h6)
;         (FStar.Pervasives.Native.Some g,
;         _h8))).
;   (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p).p.composable (FStar.Pervasives.Native.Some f,
;     _h6)
;     (FStar.Pervasives.Native.Some g,
;     _h6)
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(92,11-92,20): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.MonotonicGhostRef.fst(92,2-93,49): check_rewrite
; @Pulse.Lib.MonotonicGhostRef.fst(92,2-93,49): Tm_Rewrite
; @Pulse.Lib.MonotonicGhostRef.fst(92,2-93,49): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(92,2-93,49): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(92,2-93,49): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(92,2-93,49): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(91,2-94,30): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(91,2-94,30): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(91,2-94,30): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(91,2-94,30): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(90,2-90,44): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(90,2-90,44): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(89,2-89,15): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(89,2-89,15): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(88,2-88,44): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(88,2-88,44): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(87,2-87,24): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(87,2-87,24): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(87,2-94,30): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.gather] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x4
          @x3
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))))
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x9
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x5
          @x3
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8))))
       (HasType
        @x10
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x4)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x5)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8))))))
      ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.MonotonicGhostRef.fst(92,54-92,56)
      (or
       label_1
       ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.MonotonicGhostRef.fst(92,54-92,56)
       (Valid
        ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.MonotonicGhostRef.fst(92,54-92,56)
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (FStar.PCM.__proj__Mkpcm___item__composable@tok U_zero)
            (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1))
           (FStar.PCM.__proj__Mkpcm__item__p
            U_zero
            (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
            (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x4)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6)))
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
          (PulseCore.Preorder.hist U_zero @x0 @x1)
          (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x5)
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.gather, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)






; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (v: t)
;   (f: PulseCore.FractionalPermission.perm) (g: PulseCore.FractionalPermission.perm)
;   (_h6: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred f v _h6))
;   (_h8: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred g v _h8))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;         (FStar.Pervasives.Native.Some f,
;         _h6)
;         (FStar.Pervasives.Native.Some g,
;         _h8))).
;   f +. g >. 0.0R
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(93,11-93,20): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.MonotonicGhostRef.fst(92,2-93,49): check_rewrite
; @Pulse.Lib.MonotonicGhostRef.fst(92,2-93,49): Tm_Rewrite
; @Pulse.Lib.MonotonicGhostRef.fst(92,2-93,49): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(92,2-93,49): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(92,2-93,49): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(92,2-93,49): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(91,2-94,30): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(91,2-94,30): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(91,2-94,30): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(91,2-94,30): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(90,2-90,44): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(90,2-90,44): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(89,2-89,15): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(89,2-89,15): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(88,2-88,44): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(88,2-88,44): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(87,2-87,24): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(87,2-87,24): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(87,2-94,30): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.gather] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x4
          @x3
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))))
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x9
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x5
          @x3
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8))))
       (HasType
        @x10
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x4)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x5)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.gather, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)








; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_3d2609e4e622c8d5d93204e0e76e6103))
  :named @kick_partial_app_3d2609e4e622c8d5d93204e0e76e6103))

; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (v: t)
;   (f: PulseCore.FractionalPermission.perm) (g: PulseCore.FractionalPermission.perm)
;   (_h6: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred f v _h6))
;   (_h8: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred g v _h8))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;         (FStar.Pervasives.Native.Some f,
;         _h6)
;         (FStar.Pervasives.Native.Some g,
;         _h8))).
;   Pulse.Lib.GhostPCMReference.pts_to r
;     ((Pulse.Lib.PCM.FractionalPreorder.fp_pcm p).p.op (FStar.Pervasives.Native.Some f,
;         _h6)
;         (FStar.Pervasives.Native.Some g,
;         _h6)) ==
;   Pulse.Lib.GhostPCMReference.pts_to r (FStar.Pervasives.Native.Some (f +. g), _h6)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.gather] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x4
          @x3
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))))
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x9
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x5
          @x3
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8))))
       (HasType
        @x10
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x4)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x5)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8))))))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(92,11-93,20); use=Pulse.Lib.MonotonicGhostRef.fst(92,11-93,20)
      (or
       label_1
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(92,11-93,20); use=Pulse.Lib.MonotonicGhostRef.fst(92,11-93,20)
       (=
        (Pulse.Lib.GhostPCMReference.pts_to
         U_zero
         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
         @x2
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.PCM.__proj__Mkpcm___item__op@tok U_zero)
             (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1))
            (FStar.PCM.__proj__Mkpcm__item__p
             U_zero
             (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
             (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)))
           (FStar.Pervasives.Native.Mktuple2
            U_zero
            U_zero
            (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
            (PulseCore.Preorder.hist U_zero @x0 @x1)
            (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x4)
            (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6)))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x5)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))))
        (Pulse.Lib.GhostPCMReference.pts_to
         U_zero
         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
         @x2
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
          (PulseCore.Preorder.hist U_zero @x0 @x1)
          (FStar.Pervasives.Native.Some
           U_zero
           PulseCore.FractionalPermission.perm
           (FStar.Real.op_Plus_Dot @x4 @x5))
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.gather, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.PCM.op (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_e4bacacd37ffee86dbfec609a586dee4 (Universe Term Term Term) Term)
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)












; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_3d2609e4e622c8d5d93204e0e76e6103))
  :named @kick_partial_app_3d2609e4e622c8d5d93204e0e76e6103))
; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (v: t)
;   (f: PulseCore.FractionalPermission.perm) (g: PulseCore.FractionalPermission.perm)
;   (_h6: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred f v _h6))
;   (_h8: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred g v _h8))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;         (FStar.Pervasives.Native.Some f,
;         _h6)
;         (FStar.Pervasives.Native.Some g,
;         _h8))).
;   FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;     (FStar.Pervasives.Native.Some f,
;     _h6)
;     (FStar.Pervasives.Native.Some g,
;     _h8) /\
;   Pulse.Lib.GhostPCMReference.pts_to r
;     (FStar.PCM.op (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;         (FStar.Pervasives.Native.Some f,
;         _h6)
;         (FStar.Pervasives.Native.Some g,
;         _h8)) ==
;   Pulse.Lib.GhostPCMReference.pts_to r
;     ((Pulse.Lib.PCM.FractionalPreorder.fp_pcm p).p.op (FStar.Pervasives.Native.Some f,
;         _h6)
;         (FStar.Pervasives.Native.Some g,
;         _h6))
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.gather] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x4
          @x3
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))))
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x9
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x5
          @x3
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8))))
       (HasType
        @x10
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x4)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x5)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8))))))
      (and
       ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostPCMReference.fsti(129,21-129,23)
       (or
        label_1
        ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostPCMReference.fsti(129,21-129,23)
        (Valid
         ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostPCMReference.fsti(129,21-129,23)
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x4)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x5)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8)))))
       (or
        label_2
        (=
         (Pulse.Lib.GhostPCMReference.pts_to
          U_zero
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
          @x2
          (FStar.PCM.op
           U_zero
           (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
           (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
           (FStar.Pervasives.Native.Mktuple2
            U_zero
            U_zero
            (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
            (PulseCore.Preorder.hist U_zero @x0 @x1)
            (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x4)
            (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))
           (FStar.Pervasives.Native.Mktuple2
            U_zero
            U_zero
            (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
            (PulseCore.Preorder.hist U_zero @x0 @x1)
            (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x5)
            (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8))))
         (Pulse.Lib.GhostPCMReference.pts_to
          U_zero
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
          @x2
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (FStar.PCM.__proj__Mkpcm___item__op@tok U_zero)
              (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1))
             (FStar.PCM.__proj__Mkpcm__item__p
              U_zero
              (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
              (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)))
            (FStar.Pervasives.Native.Mktuple2
             U_zero
             U_zero
             (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
             (PulseCore.Preorder.hist U_zero @x0 @x1)
             (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x4)
             (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6)))
           (FStar.Pervasives.Native.Mktuple2
            U_zero
            U_zero
            (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
            (PulseCore.Preorder.hist U_zero @x0 @x1)
            (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x5)
            (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.gather, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)







; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (v: t)
;   (f: PulseCore.FractionalPermission.perm) (g: PulseCore.FractionalPermission.perm)
;   (_h6: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred f v _h6))
;   (_h8: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred g v _h8))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;         (FStar.Pervasives.Native.Some f,
;         _h6)
;         (FStar.Pervasives.Native.Some g,
;         _h8))) (__: Prims.unit).
;   Pulse.Lib.MonotonicGhostRef.pts_to_pred (f +. g) v _h6
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(94,2-94,29): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(94,2-94,29): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(92,2-93,49): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(92,2-93,49): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(92,2-93,49): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(92,2-93,49): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(91,2-94,30): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(91,2-94,30): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(91,2-94,30): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(91,2-94,30): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(90,2-90,44): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(90,2-90,44): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(89,2-89,15): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(89,2-89,15): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(88,2-88,44): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(88,2-88,44): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(87,2-87,24): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(87,2-87,24): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(87,2-94,30): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.gather] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 PulseCore.FractionalPermission.perm)
       (HasType @x5 PulseCore.FractionalPermission.perm)
       (HasType @x6 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x4
          @x3
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))))
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x9
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x5
          @x3
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8))))
       (HasType
        @x10
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x4)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x5)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x8)))))
       (HasType @x11 Prims.unit))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-94,28); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-94,28)
      (or
       label_1
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-94,28); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-94,28)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-94,28); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-94,28)
        (Pulse.Lib.MonotonicGhostRef.pts_to_pred
         U_zero
         @x0
         @x1
         (FStar.Real.op_Plus_Dot @x4 @x5)
         @x3
         (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6)))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.gather, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)



(declare-fun Tm_refine_193966636d3fcbdff75ac7210c27e23d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-98,40); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-98,40)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24)
      (=
       (PulseCore.Preorder.curval
        U_zero
        @x2
        @x3
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; haseq for Tm_refine_193966636d3fcbdff75ac7210c27e23d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))



; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (u1085: t)
;   (_h4: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h4 /\ PulseCore.Preorder.curval _h4 == u1085)).
;   PulseCore.Preorder.qhistory p _h4 /\ Cons? _h4 ==> PulseCore.Preorder.qhistory p _h4
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(103,18-103,27): core_check_term
; @Pulse.Lib.MonotonicGhostRef.fst(103,2-103,40): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(103,2-103,40): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(102,2-102,17): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(102,2-102,17): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(102,2-106,22): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.dup_snapshot] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x5 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x4 @x3))
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(103,7-103,8)
       (Valid
        ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(103,7-103,8)
        (PulseCore.Preorder.qhistory
         U_zero
         @x0
         @x1
         (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x4)))
       ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(103,7-103,8)
       (BoxBool_proj_0
        (Prims.uu___is_Cons
         U_zero
         @x0
         (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x4))))
      ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
      (or
       label_1
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
       (Valid
        ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
        (PulseCore.Preorder.qhistory
         U_zero
         @x0
         @x1
         (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x4)))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.dup_snapshot, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)



(declare-fun Tm_refine_193966636d3fcbdff75ac7210c27e23d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-98,40); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-98,40)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24)
      (=
       (PulseCore.Preorder.curval
        U_zero
        @x2
        @x3
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; haseq for Tm_refine_193966636d3fcbdff75ac7210c27e23d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))


; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (u1592: t)
;   (_h4: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h4 /\ PulseCore.Preorder.curval _h4 == u1592)).
;   FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;     (FStar.Pervasives.Native.None,
;     _h4)
;     (FStar.Pervasives.Native.None,
;     _h4)
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(104,2-104,10): core_check_term_at_type
; @Pulse.Lib.MonotonicGhostRef.fst(104,2-104,32): st
; @Pulse.Lib.MonotonicGhostRef.fst(104,2-104,32): Tm_ST
; @Pulse.Lib.MonotonicGhostRef.fst(104,2-106,22): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(104,2-106,22): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(104,2-106,22): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(104,2-106,22): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(103,2-103,40): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(103,2-103,40): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(102,2-102,17): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(102,2-102,17): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(102,2-106,22): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.dup_snapshot] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x5 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x4 @x3)))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.MonotonicGhostRef.fst(104,5-104,10)
      (or
       label_1
       ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.MonotonicGhostRef.fst(104,5-104,10)
       (Valid
        ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.MonotonicGhostRef.fst(104,5-104,10)
        (FStar.PCM.composable
         U_zero
         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
          (PulseCore.Preorder.hist U_zero @x0 @x1)
          (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x4))
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
          (PulseCore.Preorder.hist U_zero @x0 @x1)
          (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x4))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.dup_snapshot, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)



(declare-fun Tm_refine_193966636d3fcbdff75ac7210c27e23d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-98,40); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-98,40)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24)
      (=
       (PulseCore.Preorder.curval
        U_zero
        @x2
        @x3
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; haseq for Tm_refine_193966636d3fcbdff75ac7210c27e23d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))



; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (u1764: t)
;   (_h4: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h4 /\ PulseCore.Preorder.curval _h4 == u1764)).
;   Pulse.Lib.GhostPCMReference.pts_to r (FStar.Pervasives.Native.None, _h4) ==
;   Pulse.Lib.GhostPCMReference.pts_to r
;     (FStar.PCM.op (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;         (FStar.Pervasives.Native.None,
;         _h4)
;         (FStar.Pervasives.Native.None,
;         _h4))
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.dup_snapshot] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x5 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x4 @x3)))
      (or
       label_1
       (=
        (Pulse.Lib.GhostPCMReference.pts_to
         U_zero
         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
         @x2
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
          (PulseCore.Preorder.hist U_zero @x0 @x1)
          (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x4)))
        (Pulse.Lib.GhostPCMReference.pts_to
         U_zero
         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
         @x2
         (FStar.PCM.op
          U_zero
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
           (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x4))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
           (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x4)))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.dup_snapshot, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



(declare-fun Tm_refine_193966636d3fcbdff75ac7210c27e23d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-98,40); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-98,40)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24)
      (=
       (PulseCore.Preorder.curval
        U_zero
        @x2
        @x3
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; haseq for Tm_refine_193966636d3fcbdff75ac7210c27e23d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))


; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (u1995: t)
;   (_h4: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h4 /\ PulseCore.Preorder.curval _h4 == u1995))
;   (__: Prims.unit).
;   Cons? _h4 /\ PulseCore.Preorder.curval _h4 == u1995
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(106,2-106,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(106,2-106,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(105,2-105,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(105,2-105,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(104,2-106,22): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(104,2-106,22): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(104,2-106,22): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(104,2-106,22): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(103,2-103,40): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(103,2-103,40): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(102,2-102,17): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(102,2-102,17): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(102,2-106,22): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.dup_snapshot] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x5 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x4 @x3))
       (HasType @x6 Prims.unit))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-106,20); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-106,20)
      (and
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-98,40); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-98,40)
       (or
        label_1
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-98,40); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-98,40)
        (BoxBool_proj_0
         (Prims.uu___is_Cons
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x4))))
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-106,20); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-106,20)
       (or
        label_2
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-106,20); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-106,20)
        (=
         (PulseCore.Preorder.curval
          U_zero
          @x0
          @x1
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x4))
         @x3))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.dup_snapshot, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



(declare-fun Tm_refine_193966636d3fcbdff75ac7210c27e23d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-98,40); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-98,40)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24)
      (=
       (PulseCore.Preorder.curval
        U_zero
        @x2
        @x3
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; haseq for Tm_refine_193966636d3fcbdff75ac7210c27e23d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-99,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))


; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (u2086: t)
;   (_h4: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h4 /\ PulseCore.Preorder.curval _h4 == u2086))
;   (__: Prims.unit).
;   Cons? _h4 /\ PulseCore.Preorder.curval _h4 == u2086
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(105,2-105,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(105,2-105,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(104,2-106,22): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(104,2-106,22): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(104,2-106,22): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(104,2-106,22): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(103,2-103,40): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(103,2-103,40): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(102,2-102,17): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(102,2-102,17): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(102,2-106,22): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.dup_snapshot] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x5 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x4 @x3))
       (HasType @x6 Prims.unit))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-105,20); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-105,20)
      (and
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-98,40); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-98,40)
       (or
        label_1
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-98,40); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-98,40)
        (BoxBool_proj_0
         (Prims.uu___is_Cons
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x4))))
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-105,20); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-105,20)
       (or
        label_2
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-105,20); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-105,20)
        (=
         (PulseCore.Preorder.curval
          U_zero
          @x0
          @x1
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x4))
         @x3))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.dup_snapshot, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)




; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_d161db259564a271b053674c74f4e030))
  :named @kick_partial_app_d161db259564a271b053674c74f4e030))
; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: t)
;   (_h5: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred f v _h5)).
;   (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p).p.composable (FStar.Pervasives.Native.Some f,
;     _h5)
;     (FStar.Pervasives.Native.None,
;     _h5)
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(120,11-120,20): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): check_rewrite
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): Tm_Rewrite
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(118,2-118,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(118,2-118,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(117,2-117,15): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(117,2-117,15): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(117,2-123,22): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.take_snapshot] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 @x0)
       (HasType @x5 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x3
          @x4
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x5)))))
      ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.MonotonicGhostRef.fst(120,53-120,55)
      (or
       label_1
       ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.MonotonicGhostRef.fst(120,53-120,55)
       (Valid
        ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.MonotonicGhostRef.fst(120,53-120,55)
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (FStar.PCM.__proj__Mkpcm___item__composable@tok U_zero)
            (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1))
           (FStar.PCM.__proj__Mkpcm__item__p
            U_zero
            (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
            (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x3)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x5)))
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
          (PulseCore.Preorder.hist U_zero @x0 @x1)
          (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x5))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.take_snapshot, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)





; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_3d2609e4e622c8d5d93204e0e76e6103))
  :named @kick_partial_app_3d2609e4e622c8d5d93204e0e76e6103))
; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: t)
;   (_h5: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred f v _h5)).
;   Pulse.Lib.GhostPCMReference.pts_to r (FStar.Pervasives.Native.Some f, _h5) ==
;   Pulse.Lib.GhostPCMReference.pts_to r
;     ((Pulse.Lib.PCM.FractionalPreorder.fp_pcm p).p.op (FStar.Pervasives.Native.Some f,
;         _h5)
;         (FStar.Pervasives.Native.None,
;         _h5))
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.take_snapshot] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 @x0)
       (HasType @x5 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x3
          @x4
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x5)))))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(119,11-120,20); use=Pulse.Lib.MonotonicGhostRef.fst(119,11-120,20)
      (or
       label_1
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(119,11-120,20); use=Pulse.Lib.MonotonicGhostRef.fst(119,11-120,20)
       (=
        (Pulse.Lib.GhostPCMReference.pts_to
         U_zero
         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
         @x2
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
          (PulseCore.Preorder.hist U_zero @x0 @x1)
          (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x3)
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x5)))
        (Pulse.Lib.GhostPCMReference.pts_to
         U_zero
         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
         @x2
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.PCM.__proj__Mkpcm___item__op@tok U_zero)
             (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1))
            (FStar.PCM.__proj__Mkpcm__item__p
             U_zero
             (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
             (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)))
           (FStar.Pervasives.Native.Mktuple2
            U_zero
            U_zero
            (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
            (PulseCore.Preorder.hist U_zero @x0 @x1)
            (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x3)
            (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x5)))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x5)))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.take_snapshot, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)




; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: t)
;   (_h5: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred f v _h5))
;   (__: Prims.unit).
;   FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;     (FStar.Pervasives.Native.Some f,
;     _h5)
;     (FStar.Pervasives.Native.None,
;     _h5)
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(121,2-121,10): core_check_term_at_type
; @Pulse.Lib.MonotonicGhostRef.fst(121,2-121,34): st
; @Pulse.Lib.MonotonicGhostRef.fst(121,2-121,34): Tm_ST
; @Pulse.Lib.MonotonicGhostRef.fst(121,2-123,22): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(121,2-123,22): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(121,2-123,22): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(121,2-123,22): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(118,2-118,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(118,2-118,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(117,2-117,15): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(117,2-117,15): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(117,2-123,22): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.take_snapshot] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 @x0)
       (HasType @x5 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x3
          @x4
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x5))))
       (HasType @x7 Prims.unit))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.MonotonicGhostRef.fst(121,5-121,10)
      (or
       label_1
       ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.MonotonicGhostRef.fst(121,5-121,10)
       (Valid
        ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.MonotonicGhostRef.fst(121,5-121,10)
        (FStar.PCM.composable
         U_zero
         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
          (PulseCore.Preorder.hist U_zero @x0 @x1)
          (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x3)
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x5))
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
          (PulseCore.Preorder.hist U_zero @x0 @x1)
          (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x5))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.take_snapshot, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: t)
;   (_h5: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred f v _h5))
;   (__: Prims.unit)
;   (__: Prims.unit).
;   Cons? _h5 /\ PulseCore.Preorder.curval _h5 == v
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(123,2-123,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(123,2-123,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(122,2-122,22): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(122,2-122,22): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(121,2-123,22): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(121,2-123,22): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(121,2-123,22): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(121,2-123,22): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(118,2-118,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(118,2-118,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(117,2-117,15): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(117,2-117,15): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(117,2-123,22): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.take_snapshot] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 @x0)
       (HasType @x5 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x3
          @x4
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x5))))
       (HasType @x7 Prims.unit)
       (HasType @x8 Prims.unit))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-123,20); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-123,20)
      (and
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-113,41); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-113,41)
       (or
        label_1
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-113,41); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-113,41)
        (BoxBool_proj_0
         (Prims.uu___is_Cons
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x5))))
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-123,20); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-123,20)
       (or
        label_2
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-123,20); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-123,20)
        (=
         (PulseCore.Preorder.curval
          U_zero
          @x0
          @x1
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x5))
         @x4))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.take_snapshot, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)






; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: t)
;   (_h5: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred f v _h5))
;   (__: Prims.unit)
;   (__: Prims.unit).
;   PulseCore.Preorder.qhistory p _h5 /\ Cons? _h5 ==> PulseCore.Preorder.qhistory p _h5 /\ Cons? _h5
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(46,4-47,54): core_check_term
; @Pulse.Lib.MonotonicGhostRef.fst(46,4-47,54): check_intro_exists
; @Pulse.Lib.MonotonicGhostRef.fst(123,2-123,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(123,2-123,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(122,2-122,22): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(122,2-122,22): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(121,2-123,22): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(121,2-123,22): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(121,2-123,22): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(121,2-123,22): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(118,2-118,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(118,2-118,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(117,2-117,15): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(117,2-117,15): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(117,2-123,22): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.take_snapshot] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 @x0)
       (HasType @x5 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x3
          @x4
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x5))))
       (HasType @x7 Prims.unit)
       (HasType @x8 Prims.unit)
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
       (Valid
        ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
        (PulseCore.Preorder.qhistory
         U_zero
         @x0
         @x1
         (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x5)))
       ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-47,54)
       (BoxBool_proj_0
        (Prims.uu___is_Cons
         U_zero
         @x0
         (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x5))))
      ;; def=PulseCore.Preorder.fst(94,50-217,58); use=PulseCore.Preorder.fst(94,50-220,50)
      (and
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
       (or
        label_1
        ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
        (Valid
         ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
         (PulseCore.Preorder.qhistory
          U_zero
          @x0
          @x1
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x5))))
       ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(220,45-220,50)
       (or
        label_2
        ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(220,45-220,50)
        (BoxBool_proj_0
         (Prims.uu___is_Cons
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x5))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.take_snapshot, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)



; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (f: PulseCore.FractionalPermission.perm)
;   (v: t)
;   (_h5: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred f v _h5))
;   (__: Prims.unit)
;   (__: Prims.unit).
;   Pulse.Lib.MonotonicGhostRef.pts_to_pred f v _h5
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(122,2-122,22): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(122,2-122,22): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(121,2-123,22): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(121,2-123,22): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(121,2-123,22): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(121,2-123,22): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(119,2-120,68): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(118,2-118,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(118,2-118,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(117,2-117,15): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(117,2-117,15): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(117,2-123,22): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.take_snapshot] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 @x0)
       (HasType @x5 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x6
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x3
          @x4
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x5))))
       (HasType @x7 Prims.unit)
       (HasType @x8 Prims.unit))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-122,21); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-122,21)
      (or
       label_1
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-122,21); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-122,21)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-122,21); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-122,21)
        (Pulse.Lib.MonotonicGhostRef.pts_to_pred
         U_zero
         @x0
         @x1
         @x3
         @x4
         (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x5)))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.take_snapshot, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)





(declare-fun Tm_refine_193966636d3fcbdff75ac7210c27e23d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-127,43); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-127,43)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
      (=
       (PulseCore.Preorder.curval
        U_zero
        @x2
        @x3
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; haseq for Tm_refine_193966636d3fcbdff75ac7210c27e23d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))



; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (f: PulseCore.FractionalPermission.perm) (v: t) (u1694: t)
;   (_h6: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred f v _h6))
;   (_h8: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h8 /\ PulseCore.Preorder.curval _h8 == u1694)).
;   PulseCore.Preorder.qhistory p _h8 /\ Cons? _h8 ==> PulseCore.Preorder.qhistory p _h8
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(135,19-135,28): core_check_term
; @Pulse.Lib.MonotonicGhostRef.fst(135,2-135,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(135,2-135,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(134,2-134,17): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(134,2-134,17): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(133,2-133,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(133,2-133,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(132,2-132,15): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(132,2-132,15): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(132,2-139,23): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.recall_snapshot] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 @x0)
       (HasType @x5 @x0)
       (HasType @x6 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x3
          @x4
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))))
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x9 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x8 @x5))
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(135,7-135,9)
       (Valid
        ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(135,7-135,9)
        (PulseCore.Preorder.qhistory
         U_zero
         @x0
         @x1
         (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x8)))
       ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(135,7-135,9)
       (BoxBool_proj_0
        (Prims.uu___is_Cons
         U_zero
         @x0
         (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x8))))
      ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
      (or
       label_1
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
       (Valid
        ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
        (PulseCore.Preorder.qhistory
         U_zero
         @x0
         @x1
         (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x8)))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.recall_snapshot, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)





(declare-fun Tm_refine_193966636d3fcbdff75ac7210c27e23d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-127,43); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-127,43)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
      (=
       (PulseCore.Preorder.curval
        U_zero
        @x2
        @x3
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; haseq for Tm_refine_193966636d3fcbdff75ac7210c27e23d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))




; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (f: PulseCore.FractionalPermission.perm) (v: t) (u2390: t)
;   (_h6: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred f v _h6))
;   (_h8: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h8 /\ PulseCore.Preorder.curval _h8 == u2390))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;         (FStar.Pervasives.Native.Some f,
;         _h6)
;         (FStar.Pervasives.Native.None,
;         _h8))).
;   FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;     (FStar.Pervasives.Native.Some f,
;     _h6)
;     (FStar.Pervasives.Native.None,
;     _h8)
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-137,10): core_check_term_at_type
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-137,35): st
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-137,35): Tm_ST
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-139,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-139,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-139,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-139,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(136,2-139,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(136,2-139,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(136,2-139,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(136,2-139,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(135,2-135,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(135,2-135,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(134,2-134,17): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(134,2-134,17): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(133,2-133,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(133,2-133,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(132,2-132,15): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(132,2-132,15): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(132,2-139,23): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.recall_snapshot] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 @x0)
       (HasType @x5 @x0)
       (HasType @x6 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x3
          @x4
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))))
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x9 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x8 @x5))
       (HasType
        @x10
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x3)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
           (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x8))))))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.MonotonicGhostRef.fst(137,5-137,10)
      (or
       label_1
       ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.MonotonicGhostRef.fst(137,5-137,10)
       (Valid
        ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.MonotonicGhostRef.fst(137,5-137,10)
        (FStar.PCM.composable
         U_zero
         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
          (PulseCore.Preorder.hist U_zero @x0 @x1)
          (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x3)
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
          (PulseCore.Preorder.hist U_zero @x0 @x1)
          (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x8))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.recall_snapshot, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)





(declare-fun Tm_refine_193966636d3fcbdff75ac7210c27e23d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-127,43); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-127,43)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
      (=
       (PulseCore.Preorder.curval
        U_zero
        @x2
        @x3
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; haseq for Tm_refine_193966636d3fcbdff75ac7210c27e23d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))


; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (f: PulseCore.FractionalPermission.perm) (v: t) (u2688: t)
;   (_h6: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred f v _h6))
;   (_h8: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h8 /\ PulseCore.Preorder.curval _h8 == u2688))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;         (FStar.Pervasives.Native.Some f,
;         _h6)
;         (FStar.Pervasives.Native.None,
;         _h8))) (__: Prims.unit).
;   p u2688 v
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(139,2-139,22): check_return
; @Pulse.Lib.MonotonicGhostRef.fst(139,2-139,22): Tm_Return
; @Pulse.Lib.MonotonicGhostRef.fst(139,2-139,22): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(139,2-139,22): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(138,2-138,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(138,2-138,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-139,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-139,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-139,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-139,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(136,2-139,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(136,2-139,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(136,2-139,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(136,2-139,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(135,2-135,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(135,2-135,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(134,2-134,17): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(134,2-134,17): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(133,2-133,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(133,2-133,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(132,2-132,15): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(132,2-132,15): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(132,2-139,23): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.recall_snapshot] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 @x0)
       (HasType @x5 @x0)
       (HasType @x6 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x3
          @x4
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))))
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x9 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x8 @x5))
       (HasType
        @x10
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x3)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
           (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x8)))))
       (HasType @x11 Prims.unit))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(130,16-130,17); use=Pulse.Lib.MonotonicGhostRef.fst(130,16-130,17)
      (or
       label_1
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(130,16-130,17); use=Pulse.Lib.MonotonicGhostRef.fst(130,16-130,17)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(130,16-130,17); use=Pulse.Lib.MonotonicGhostRef.fst(130,16-130,17)
        (ApplyTT (ApplyTT @x1 @x5) @x4))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.recall_snapshot, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)





(declare-fun Tm_refine_193966636d3fcbdff75ac7210c27e23d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-127,43); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-127,43)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
      (=
       (PulseCore.Preorder.curval
        U_zero
        @x2
        @x3
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; haseq for Tm_refine_193966636d3fcbdff75ac7210c27e23d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))


; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (f: PulseCore.FractionalPermission.perm) (v: t) (u2838: t)
;   (_h6: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred f v _h6))
;   (_h8: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h8 /\ PulseCore.Preorder.curval _h8 == u2838))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;         (FStar.Pervasives.Native.Some f,
;         _h6)
;         (FStar.Pervasives.Native.None,
;         _h8))) (__: Prims.unit) (__: Prims.unit) (__: Prims.squash (p u2838 v)).
;   p u2838 v
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(139,2-139,22): check_return
; @Pulse.Lib.MonotonicGhostRef.fst(139,2-139,22): Tm_Return
; @Pulse.Lib.MonotonicGhostRef.fst(139,2-139,22): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(139,2-139,22): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(138,2-138,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(138,2-138,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-139,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-139,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-139,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-139,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(136,2-139,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(136,2-139,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(136,2-139,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(136,2-139,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(135,2-135,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(135,2-135,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(134,2-134,17): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(134,2-134,17): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(133,2-133,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(133,2-133,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(132,2-132,15): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(132,2-132,15): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(132,2-139,23): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.recall_snapshot] (...)’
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
      (@x11 Term)
      (@x12 Term)
      (@x13 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 @x0)
       (HasType @x5 @x0)
       (HasType @x6 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x3
          @x4
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))))
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x9 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x8 @x5))
       (HasType
        @x10
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x3)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
           (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x8)))))
       (HasType @x11 Prims.unit)
       (HasType @x12 Prims.unit)
       (HasType @x13 (Prims.squash (ApplyTT (ApplyTT @x1 @x5) @x4))))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(130,16-130,17); use=Pulse.Lib.MonotonicGhostRef.fst(130,16-130,17)
      (or
       label_1
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(130,16-130,17); use=Pulse.Lib.MonotonicGhostRef.fst(130,16-130,17)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(130,16-130,17); use=Pulse.Lib.MonotonicGhostRef.fst(130,16-130,17)
        (ApplyTT (ApplyTT @x1 @x5) @x4))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.recall_snapshot, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)





(declare-fun Tm_refine_193966636d3fcbdff75ac7210c27e23d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-127,43); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-127,43)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
      (=
       (PulseCore.Preorder.curval
        U_zero
        @x2
        @x3
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; haseq for Tm_refine_193966636d3fcbdff75ac7210c27e23d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))



; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (f: PulseCore.FractionalPermission.perm) (v: t) (u2998: t)
;   (_h6: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred f v _h6))
;   (_h8: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h8 /\ PulseCore.Preorder.curval _h8 == u2998))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;         (FStar.Pervasives.Native.Some f,
;         _h6)
;         (FStar.Pervasives.Native.None,
;         _h8))) (__: Prims.unit).
;   Pulse.Lib.MonotonicGhostRef.pts_to_pred f v _h6
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(139,2-139,22): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(139,2-139,22): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(138,2-138,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(138,2-138,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-139,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-139,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-139,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-139,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(136,2-139,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(136,2-139,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(136,2-139,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(136,2-139,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(135,2-135,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(135,2-135,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(134,2-134,17): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(134,2-134,17): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(133,2-133,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(133,2-133,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(132,2-132,15): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(132,2-132,15): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(132,2-139,23): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.recall_snapshot] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 @x0)
       (HasType @x5 @x0)
       (HasType @x6 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x3
          @x4
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))))
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x9 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x8 @x5))
       (HasType
        @x10
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x3)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
           (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x8)))))
       (HasType @x11 Prims.unit))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-139,21); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-139,21)
      (or
       label_1
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-139,21); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-139,21)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-139,21); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-139,21)
        (Pulse.Lib.MonotonicGhostRef.pts_to_pred
         U_zero
         @x0
         @x1
         @x3
         @x4
         (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6)))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.recall_snapshot, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)





(declare-fun Tm_refine_193966636d3fcbdff75ac7210c27e23d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-127,43); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-127,43)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
      (=
       (PulseCore.Preorder.curval
        U_zero
        @x2
        @x3
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; haseq for Tm_refine_193966636d3fcbdff75ac7210c27e23d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-129,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))




; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (f: PulseCore.FractionalPermission.perm) (v: t) (u3174: t)
;   (_h6: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred f v _h6))
;   (_h8: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h8 /\ PulseCore.Preorder.curval _h8 == u3174))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;         (FStar.Pervasives.Native.Some f,
;         _h6)
;         (FStar.Pervasives.Native.None,
;         _h8))) (__: Prims.unit).
;   Cons? _h8 /\ PulseCore.Preorder.curval _h8 == u3174
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(138,2-138,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(138,2-138,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-139,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-139,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-139,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(137,2-139,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(136,2-139,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(136,2-139,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(136,2-139,23): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(136,2-139,23): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(135,2-135,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(135,2-135,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(134,2-134,17): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(134,2-134,17): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(133,2-133,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(133,2-133,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(132,2-132,15): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(132,2-132,15): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(132,2-139,23): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.recall_snapshot] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 PulseCore.FractionalPermission.perm)
       (HasType @x4 @x0)
       (HasType @x5 @x0)
       (HasType @x6 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          @x3
          @x4
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))))
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x9 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x8 @x5))
       (HasType
        @x10
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm @x3)
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
           (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x8)))))
       (HasType @x11 Prims.unit))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-138,20); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-138,20)
      (and
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-127,43); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-127,43)
       (or
        label_1
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-127,43); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-127,43)
        (BoxBool_proj_0
         (Prims.uu___is_Cons
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x8))))
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-138,20); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-138,20)
       (or
        label_2
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-138,20); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-138,20)
        (=
         (PulseCore.Preorder.curval
          U_zero
          @x0
          @x1
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x8))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.recall_snapshot, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
  :named refinement_kinding_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,22-144,30); use=Pulse.Lib.MonotonicGhostRef.fst(144,22-144,30)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,34-144,42); use=Pulse.Lib.MonotonicGhostRef.fst(144,34-144,42)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x2 @x3) @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
  :named refinement_interpretation_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
; haseq for Tm_refine_baf00289eb14941b37fb8e71a04bb0f1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_baf00289eb14941b37fb8e71a04bb0f1))
  :named haseqTm_refine_baf00289eb14941b37fb8e71a04bb0f1))
; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (s: Pulse.Lib.MonotonicGhostRef.mref p)
;   (h0: FStar.Ghost.erased (PulseCore.Preorder.hist p))
;   (h1: FStar.Ghost.erased (PulseCore.Preorder.hist p))
;   (__: Prims.squash (Cons? h0 /\ Cons? h1))
;   (__: Prims.unit).
;   Cons? h0 /\ Cons? h1
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(146,12-151,3): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.MonotonicGhostRef.fst(153,2-156,77): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.snapshots_related_alt] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (PulseCore.Preorder.hist U_zero @x0 @x1)))
       (HasType @x5 (FStar.Ghost.erased U_zero (PulseCore.Preorder.hist U_zero @x0 @x1)))
       (HasType @x6 (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x4 @x5))
       (HasType @x7 Prims.unit))
      ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(217,51-217,58)
      (and
       ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(217,51-217,58)
       (or
        label_1
        ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(217,51-217,58)
        (BoxBool_proj_0
         (Prims.uu___is_Cons
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x4))))
       ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(217,51-217,58)
       (or
        label_2
        ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(217,51-217,58)
        (BoxBool_proj_0
         (Prims.uu___is_Cons
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x5))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.snapshots_related_alt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: Name Pulse.Lib.Core.elim_slprop_equiv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(104,62-104,70)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Core.elim_slprop_equiv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(104,62-104,70)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(104,62-104,70)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Core.elim_slprop_equiv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(104,62-104,70)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
  :named refinement_kinding_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,22-144,30); use=Pulse.Lib.MonotonicGhostRef.fst(144,22-144,30)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,34-144,42); use=Pulse.Lib.MonotonicGhostRef.fst(144,34-144,42)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x2 @x3) @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
  :named refinement_interpretation_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
; haseq for Tm_refine_baf00289eb14941b37fb8e71a04bb0f1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_baf00289eb14941b37fb8e71a04bb0f1))
  :named haseqTm_refine_baf00289eb14941b37fb8e71a04bb0f1))

; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (s: Pulse.Lib.MonotonicGhostRef.mref p)
;   (h0: FStar.Ghost.erased (PulseCore.Preorder.hist p))
;   (h1: FStar.Ghost.erased (PulseCore.Preorder.hist p))
;   (__: Prims.squash (Cons? h0 /\ Cons? h1))
;   (__: Prims.squash (r == s)).
;   s == r
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.snapshots_related_alt] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (PulseCore.Preorder.hist U_zero @x0 @x1)))
       (HasType @x5 (FStar.Ghost.erased U_zero (PulseCore.Preorder.hist U_zero @x0 @x1)))
       (HasType @x6 (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x4 @x5))
       (HasType @x7 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(153,15-153,21); use=Pulse.Lib.MonotonicGhostRef.fst(153,15-153,21)
      (or
       label_1
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(153,15-153,21); use=Pulse.Lib.MonotonicGhostRef.fst(153,15-153,21)
       (= @x3 @x2)))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.snapshots_related_alt, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
  :named refinement_kinding_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,22-144,30); use=Pulse.Lib.MonotonicGhostRef.fst(144,22-144,30)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,34-144,42); use=Pulse.Lib.MonotonicGhostRef.fst(144,34-144,42)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x2 @x3) @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
  :named refinement_interpretation_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
; haseq for Tm_refine_baf00289eb14941b37fb8e71a04bb0f1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_baf00289eb14941b37fb8e71a04bb0f1))
  :named haseqTm_refine_baf00289eb14941b37fb8e71a04bb0f1))

; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (s: Pulse.Lib.MonotonicGhostRef.mref p)
;   (h0: FStar.Ghost.erased (PulseCore.Preorder.hist p))
;   (h1: FStar.Ghost.erased (PulseCore.Preorder.hist p))
;   (__: Prims.squash (Cons? h0 /\ Cons? h1))
;   (__: Prims.squash (r == s))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;         (FStar.Pervasives.Native.None,
;         h0)
;         (FStar.Pervasives.Native.None,
;         h1))).
;   FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;     (FStar.Pervasives.Native.None,
;     h0)
;     (FStar.Pervasives.Native.None,
;     h1)
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(155,2-155,10): core_check_term_at_type
; @Pulse.Lib.MonotonicGhostRef.fst(155,2-155,16): st
; @Pulse.Lib.MonotonicGhostRef.fst(155,2-155,16): Tm_ST
; @Pulse.Lib.MonotonicGhostRef.fst(155,2-156,77): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(155,2-156,77): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(155,2-156,77): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(155,2-156,77): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(154,2-156,77): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(154,2-156,77): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(154,2-156,77): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(154,2-156,77): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(153,2-153,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(153,2-153,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(153,2-156,77): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.snapshots_related_alt] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (PulseCore.Preorder.hist U_zero @x0 @x1)))
       (HasType @x5 (FStar.Ghost.erased U_zero (PulseCore.Preorder.hist U_zero @x0 @x1)))
       (HasType @x6 (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x4 @x5))
       (HasType @x7 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
       (HasType
        @x8
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
           (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x4))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
           (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x5))))))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.MonotonicGhostRef.fst(155,5-155,10)
      (or
       label_1
       ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.MonotonicGhostRef.fst(155,5-155,10)
       (Valid
        ;; def=Pulse.Lib.GhostPCMReference.fsti(113,10-113,20); use=Pulse.Lib.MonotonicGhostRef.fst(155,5-155,10)
        (FStar.PCM.composable
         U_zero
         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
          (PulseCore.Preorder.hist U_zero @x0 @x1)
          (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
          (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x4))
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
          (PulseCore.Preorder.hist U_zero @x0 @x1)
          (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
          (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x5))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.snapshots_related_alt, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
  :named refinement_kinding_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,22-144,30); use=Pulse.Lib.MonotonicGhostRef.fst(144,22-144,30)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,34-144,42); use=Pulse.Lib.MonotonicGhostRef.fst(144,34-144,42)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x2 @x3) @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
  :named refinement_interpretation_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
; haseq for Tm_refine_baf00289eb14941b37fb8e71a04bb0f1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_baf00289eb14941b37fb8e71a04bb0f1))
  :named haseqTm_refine_baf00289eb14941b37fb8e71a04bb0f1))

; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (s: Pulse.Lib.MonotonicGhostRef.mref p) (h0: FStar.Ghost.erased (PulseCore.Preorder.hist p))
;   (h1: FStar.Ghost.erased (PulseCore.Preorder.hist p)) (__: Prims.squash (Cons? h0 /\ Cons? h1))
;   (__: Prims.squash (r == s))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;         (FStar.Pervasives.Native.None,
;         h0)
;         (FStar.Pervasives.Native.None,
;         h1))) (__: Prims.unit).
;   Pulse.Lib.GhostPCMReference.pts_to r (FStar.Pervasives.Native.None, h1) ==
;   Pulse.Lib.GhostPCMReference.pts_to s (FStar.Pervasives.Native.None, h1)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.snapshots_related_alt] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (PulseCore.Preorder.hist U_zero @x0 @x1)))
       (HasType @x5 (FStar.Ghost.erased U_zero (PulseCore.Preorder.hist U_zero @x0 @x1)))
       (HasType @x6 (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x4 @x5))
       (HasType @x7 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
       (HasType
        @x8
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
           (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x4))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
           (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x5)))))
       (HasType @x9 Prims.unit))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(156,11-156,55); use=Pulse.Lib.MonotonicGhostRef.fst(156,11-156,55)
      (or
       label_1
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(156,11-156,55); use=Pulse.Lib.MonotonicGhostRef.fst(156,11-156,55)
       (=
        (Pulse.Lib.GhostPCMReference.pts_to
         U_zero
         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
         @x2
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
          (PulseCore.Preorder.hist U_zero @x0 @x1)
          (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
          (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x5)))
        (Pulse.Lib.GhostPCMReference.pts_to
         U_zero
         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
         @x3
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
          (PulseCore.Preorder.hist U_zero @x0 @x1)
          (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
          (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x5))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.snapshots_related_alt, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
  :named refinement_kinding_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,22-144,30); use=Pulse.Lib.MonotonicGhostRef.fst(144,22-144,30)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,34-144,42); use=Pulse.Lib.MonotonicGhostRef.fst(144,34-144,42)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x2 @x3) @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
  :named refinement_interpretation_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
; haseq for Tm_refine_baf00289eb14941b37fb8e71a04bb0f1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_baf00289eb14941b37fb8e71a04bb0f1))
  :named haseqTm_refine_baf00289eb14941b37fb8e71a04bb0f1))

; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (s: Pulse.Lib.MonotonicGhostRef.mref p) (h0: FStar.Ghost.erased (PulseCore.Preorder.hist p))
;   (h1: FStar.Ghost.erased (PulseCore.Preorder.hist p)) (__: Prims.squash (Cons? h0 /\ Cons? h1))
;   (__: Prims.squash (r == s))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;         (FStar.Pervasives.Native.None,
;         h0)
;         (FStar.Pervasives.Native.None,
;         h1))) (__: Prims.unit) (__: Prims.unit).
;   p (PulseCore.Preorder.curval h0) (PulseCore.Preorder.curval h1) \/
;   p (PulseCore.Preorder.curval h1) (PulseCore.Preorder.curval h0)
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(156,2-156,76): check_return
; @Pulse.Lib.MonotonicGhostRef.fst(156,2-156,76): Tm_Return
; @Pulse.Lib.MonotonicGhostRef.fst(156,2-156,76): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(156,2-156,76): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(156,2-156,76): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(156,2-156,76): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(155,2-156,77): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(155,2-156,77): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(155,2-156,77): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(155,2-156,77): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(154,2-156,77): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(154,2-156,77): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(154,2-156,77): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(154,2-156,77): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(153,2-153,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(153,2-153,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(153,2-156,77): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.snapshots_related_alt] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (PulseCore.Preorder.hist U_zero @x0 @x1)))
       (HasType @x5 (FStar.Ghost.erased U_zero (PulseCore.Preorder.hist U_zero @x0 @x1)))
       (HasType @x6 (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x4 @x5))
       (HasType @x7 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
       (HasType
        @x8
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
           (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x4))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
           (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x5)))))
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5)
      (or
       label_1
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-149,5); use=Pulse.Lib.MonotonicGhostRef.fst(149,4-149,5)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-149,5); use=Pulse.Lib.MonotonicGhostRef.fst(149,4-149,5)
        (ApplyTT
         (ApplyTT
          @x1
          (PulseCore.Preorder.curval
           U_zero
           @x0
           @x1
           (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x4)))
         (PulseCore.Preorder.curval
          U_zero
          @x0
          @x1
          (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x5))))
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(150,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(150,4-150,5)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(150,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(150,4-150,5)
        (ApplyTT
         (ApplyTT
          @x1
          (PulseCore.Preorder.curval
           U_zero
           @x0
           @x1
           (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x5)))
         (PulseCore.Preorder.curval
          U_zero
          @x0
          @x1
          (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x4))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.snapshots_related_alt, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
  :named refinement_kinding_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,22-144,30); use=Pulse.Lib.MonotonicGhostRef.fst(144,22-144,30)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,34-144,42); use=Pulse.Lib.MonotonicGhostRef.fst(144,34-144,42)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x2 @x3) @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
  :named refinement_interpretation_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
; haseq for Tm_refine_baf00289eb14941b37fb8e71a04bb0f1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_baf00289eb14941b37fb8e71a04bb0f1))
  :named haseqTm_refine_baf00289eb14941b37fb8e71a04bb0f1))

; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (s: Pulse.Lib.MonotonicGhostRef.mref p) (h0: FStar.Ghost.erased (PulseCore.Preorder.hist p))
;   (h1: FStar.Ghost.erased (PulseCore.Preorder.hist p)) (__: Prims.squash (Cons? h0 /\ Cons? h1))
;   (__: Prims.squash (r == s))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;         (FStar.Pervasives.Native.None,
;         h0)
;         (FStar.Pervasives.Native.None,
;         h1))) (__: Prims.unit) (__: Prims.unit) (__: Prims.unit).
;   Cons? h0 /\ Cons? h1
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.Lib.MonotonicGhostRef.fst(156,2-156,76): check_return
; @Pulse.Lib.MonotonicGhostRef.fst(156,2-156,76): Tm_Return
; @Pulse.Lib.MonotonicGhostRef.fst(156,2-156,76): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(156,2-156,76): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(156,2-156,76): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(156,2-156,76): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(155,2-156,77): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(155,2-156,77): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(155,2-156,77): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(155,2-156,77): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(154,2-156,77): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(154,2-156,77): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(154,2-156,77): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(154,2-156,77): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(153,2-153,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(153,2-153,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(153,2-156,77): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.snapshots_related_alt] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (PulseCore.Preorder.hist U_zero @x0 @x1)))
       (HasType @x5 (FStar.Ghost.erased U_zero (PulseCore.Preorder.hist U_zero @x0 @x1)))
       (HasType @x6 (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x4 @x5))
       (HasType @x7 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
       (HasType
        @x8
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
           (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x4))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
           (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x5)))))
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit))
      ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(217,51-217,58)
      (and
       ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(217,51-217,58)
       (or
        label_1
        ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(217,51-217,58)
        (BoxBool_proj_0
         (Prims.uu___is_Cons
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x4))))
       ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(217,51-217,58)
       (or
        label_2
        ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(217,51-217,58)
        (BoxBool_proj_0
         (Prims.uu___is_Cons
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x5))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.snapshots_related_alt, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
  :named refinement_kinding_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,22-144,30); use=Pulse.Lib.MonotonicGhostRef.fst(144,22-144,30)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,34-144,42); use=Pulse.Lib.MonotonicGhostRef.fst(144,34-144,42)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x2 @x3) @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
  :named refinement_interpretation_Tm_refine_baf00289eb14941b37fb8e71a04bb0f1))
; haseq for Tm_refine_baf00289eb14941b37fb8e71a04bb0f1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_baf00289eb14941b37fb8e71a04bb0f1))
  :named haseqTm_refine_baf00289eb14941b37fb8e71a04bb0f1))

(declare-fun Tm_refine_ae6e8b0b7f25e8f1e6968a76562b91c8 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_ae6e8b0b7f25e8f1e6968a76562b91c8 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_ae6e8b0b7f25e8f1e6968a76562b91c8 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ae6e8b0b7f25e8f1e6968a76562b91c8))
  :named refinement_kinding_Tm_refine_ae6e8b0b7f25e8f1e6968a76562b91c8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ae6e8b0b7f25e8f1e6968a76562b91c8 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5)
      (or
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-149,5); use=Pulse.Lib.MonotonicGhostRef.fst(149,4-149,5)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-149,5); use=Pulse.Lib.MonotonicGhostRef.fst(149,4-149,5)
        (ApplyTT
         (ApplyTT
          @x2
          (PulseCore.Preorder.curval
           U_zero
           @x3
           @x2
           (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x3 @x2) @x4)))
         (PulseCore.Preorder.curval
          U_zero
          @x3
          @x2
          (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x3 @x2) @x5))))
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(150,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(150,4-150,5)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(150,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(150,4-150,5)
        (ApplyTT
         (ApplyTT
          @x2
          (PulseCore.Preorder.curval
           U_zero
           @x3
           @x2
           (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x3 @x2) @x5)))
         (PulseCore.Preorder.curval
          U_zero
          @x3
          @x2
          (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x3 @x2) @x4)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ae6e8b0b7f25e8f1e6968a76562b91c8 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_ae6e8b0b7f25e8f1e6968a76562b91c8))
  :named refinement_interpretation_Tm_refine_ae6e8b0b7f25e8f1e6968a76562b91c8))
; haseq for Tm_refine_ae6e8b0b7f25e8f1e6968a76562b91c8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ae6e8b0b7f25e8f1e6968a76562b91c8 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_ae6e8b0b7f25e8f1e6968a76562b91c8 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_ae6e8b0b7f25e8f1e6968a76562b91c8))
  :named haseqTm_refine_ae6e8b0b7f25e8f1e6968a76562b91c8))
; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (s: Pulse.Lib.MonotonicGhostRef.mref p) (h0: FStar.Ghost.erased (PulseCore.Preorder.hist p))
;   (h1: FStar.Ghost.erased (PulseCore.Preorder.hist p)) (__: Prims.squash (Cons? h0 /\ Cons? h1))
;   (__: Prims.squash (r == s))
;   (__:
;   Prims.squash (FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;         (FStar.Pervasives.Native.None,
;         h0)
;         (FStar.Pervasives.Native.None,
;         h1))) (__: Prims.unit) (__: Prims.unit) (__: Prims.unit)
;   (__:
;   Prims.squash (p (PulseCore.Preorder.curval h0) (PulseCore.Preorder.curval h1) \/
;       p (PulseCore.Preorder.curval h1) (PulseCore.Preorder.curval h0))).
;   p (PulseCore.Preorder.curval h0) (PulseCore.Preorder.curval h1) \/
;   p (PulseCore.Preorder.curval h1) (PulseCore.Preorder.curval h0)
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(156,2-156,76): check_return
; @Pulse.Lib.MonotonicGhostRef.fst(156,2-156,76): Tm_Return
; @Pulse.Lib.MonotonicGhostRef.fst(156,2-156,76): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(156,2-156,76): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(156,2-156,76): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(156,2-156,76): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(155,2-156,77): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(155,2-156,77): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(155,2-156,77): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(155,2-156,77): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(154,2-156,77): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(154,2-156,77): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(154,2-156,77): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(154,2-156,77): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(153,2-153,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(153,2-153,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(153,2-156,77): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.snapshots_related_alt] (...)’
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
      (@x11 Term)
      (@x12 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x4 (FStar.Ghost.erased U_zero (PulseCore.Preorder.hist U_zero @x0 @x1)))
       (HasType @x5 (FStar.Ghost.erased U_zero (PulseCore.Preorder.hist U_zero @x0 @x1)))
       (HasType @x6 (Tm_refine_baf00289eb14941b37fb8e71a04bb0f1 @x0 @x1 @x4 @x5))
       (HasType @x7 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
       (HasType
        @x8
        (Prims.squash
         (FStar.PCM.composable
          U_zero
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier U_zero @x0 @x1)
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm U_zero @x0 @x1)
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
           (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x4))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist U_zero @x0 @x1)
           (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
           (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x5)))))
       (HasType @x9 Prims.unit)
       (HasType @x10 Prims.unit)
       (HasType @x11 Prims.unit)
       (HasType @x12 (Tm_refine_ae6e8b0b7f25e8f1e6968a76562b91c8 @x1 @x0 @x4 @x5)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5)
      (or
       label_1
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-149,5); use=Pulse.Lib.MonotonicGhostRef.fst(149,4-149,5)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-149,5); use=Pulse.Lib.MonotonicGhostRef.fst(149,4-149,5)
        (ApplyTT
         (ApplyTT
          @x1
          (PulseCore.Preorder.curval
           U_zero
           @x0
           @x1
           (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x4)))
         (PulseCore.Preorder.curval
          U_zero
          @x0
          @x1
          (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x5))))
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(150,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(150,4-150,5)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(150,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(150,4-150,5)
        (ApplyTT
         (ApplyTT
          @x1
          (PulseCore.Preorder.curval
           U_zero
           @x0
           @x1
           (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x5)))
         (PulseCore.Preorder.curval
          U_zero
          @x0
          @x1
          (FStar.Ghost.reveal U_zero (PulseCore.Preorder.hist U_zero @x0 @x1) @x4))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.snapshots_related_alt, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (u937: t)
;   (v: t)
;   (s: Pulse.Lib.MonotonicGhostRef.mref p)
;   (__: Prims.squash (s == r)).
;   r == s
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.snapshots_related] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x5 @x2)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(168,20-168,39); use=Pulse.Lib.MonotonicGhostRef.fst(168,20-168,39)
      (or
       label_1
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(168,20-168,39); use=Pulse.Lib.MonotonicGhostRef.fst(168,20-168,39)
       (= @x2 @x5)))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.snapshots_related, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)




(declare-fun Tm_refine_193966636d3fcbdff75ac7210c27e23d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
      (=
       (PulseCore.Preorder.curval
        U_zero
        @x2
        @x3
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; haseq for Tm_refine_193966636d3fcbdff75ac7210c27e23d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))







; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (u1793: t)
;   (v: t) (s: Pulse.Lib.MonotonicGhostRef.mref p) (__: Prims.squash (s == r)) (__: Prims.unit)
;   (_h8: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h8 /\ PulseCore.Preorder.curval _h8 == v))
;   (_h10: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h10 /\ PulseCore.Preorder.curval _h10 == u1793)).
;   PulseCore.Preorder.qhistory p _h10 /\ Cons? _h10 ==> PulseCore.Preorder.qhistory p _h10
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(171,19-171,28): core_check_term
; @Pulse.Lib.MonotonicGhostRef.fst(171,2-171,49): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(171,2-171,49): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(170,2-170,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(170,2-170,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(169,2-169,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(169,2-169,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): check_tot_bind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): Tm_TotBind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.snapshots_related] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x5 @x2))
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x9 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x8 @x4))
       (HasType
        @x10
        (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x11 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x10 @x3))
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(171,7-171,9)
       (Valid
        ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(171,7-171,9)
        (PulseCore.Preorder.qhistory
         U_zero
         @x0
         @x1
         (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x10)))
       ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(171,7-171,9)
       (BoxBool_proj_0
        (Prims.uu___is_Cons
         U_zero
         @x0
         (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x10))))
      ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
      (or
       label_1
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
       (Valid
        ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
        (PulseCore.Preorder.qhistory
         U_zero
         @x0
         @x1
         (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x10)))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.snapshots_related, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)




(declare-fun Tm_refine_193966636d3fcbdff75ac7210c27e23d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
      (=
       (PulseCore.Preorder.curval
        U_zero
        @x2
        @x3
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; haseq for Tm_refine_193966636d3fcbdff75ac7210c27e23d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))







; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (u2403: t)
;   (v: t) (s: Pulse.Lib.MonotonicGhostRef.mref p) (__: Prims.squash (s == r)) (__: Prims.unit)
;   (_h8: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h8 /\ PulseCore.Preorder.curval _h8 == v))
;   (_h10: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h10 /\ PulseCore.Preorder.curval _h10 == u2403)).
;   PulseCore.Preorder.qhistory p _h8 /\ Cons? _h8 ==> PulseCore.Preorder.qhistory p _h8
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(172,19-172,28): core_check_term
; @Pulse.Lib.MonotonicGhostRef.fst(172,2-172,49): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(172,2-172,49): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(171,2-171,49): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(171,2-171,49): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(170,2-170,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(170,2-170,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(169,2-169,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(169,2-169,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): check_tot_bind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): Tm_TotBind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.snapshots_related] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x5 @x2))
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x9 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x8 @x4))
       (HasType
        @x10
        (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x11 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x10 @x3))
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(172,7-172,9)
       (Valid
        ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.MonotonicGhostRef.fst(172,7-172,9)
        (PulseCore.Preorder.qhistory
         U_zero
         @x0
         @x1
         (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x8)))
       ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(172,7-172,9)
       (BoxBool_proj_0
        (Prims.uu___is_Cons
         U_zero
         @x0
         (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x8))))
      ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
      (or
       label_1
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
       (Valid
        ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
        (PulseCore.Preorder.qhistory
         U_zero
         @x0
         @x1
         (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x8)))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.snapshots_related, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




(declare-fun Tm_refine_193966636d3fcbdff75ac7210c27e23d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
      (=
       (PulseCore.Preorder.curval
        U_zero
        @x2
        @x3
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; haseq for Tm_refine_193966636d3fcbdff75ac7210c27e23d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))






; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (u2864: t)
;   (v: t) (s: Pulse.Lib.MonotonicGhostRef.mref p) (__: Prims.squash (s == r)) (__: Prims.unit)
;   (_h8: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h8 /\ PulseCore.Preorder.curval _h8 == v))
;   (_h10: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h10 /\ PulseCore.Preorder.curval _h10 == u2864)).
;   Cons? _h10 /\ Cons? _h8
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23): core_check_term_at_type
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-173,35): st
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-173,35): Tm_ST
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(172,2-172,49): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(172,2-172,49): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(171,2-171,49): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(171,2-171,49): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(170,2-170,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(170,2-170,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(169,2-169,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(169,2-169,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): check_tot_bind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): Tm_TotBind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.snapshots_related] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x5 @x2))
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x9 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x8 @x4))
       (HasType
        @x10
        (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x11 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x10 @x3)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,21-144,43); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
      (and
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,22-144,30); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
       (or
        label_1
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,22-144,30); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
        (BoxBool_proj_0
         (Prims.uu___is_Cons
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x10))))
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,34-144,42); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
       (or
        label_2
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(144,34-144,42); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
        (BoxBool_proj_0
         (Prims.uu___is_Cons
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x8))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.snapshots_related, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)




(declare-fun Tm_refine_193966636d3fcbdff75ac7210c27e23d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
      (=
       (PulseCore.Preorder.curval
        U_zero
        @x2
        @x3
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; haseq for Tm_refine_193966636d3fcbdff75ac7210c27e23d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))




; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (u2978: t)
;   (v: t) (s: Pulse.Lib.MonotonicGhostRef.mref p) (__: Prims.squash (s == r)) (__: Prims.unit)
;   (_h8: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h8 /\ PulseCore.Preorder.curval _h8 == v))
;   (_h10: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h10 /\ PulseCore.Preorder.curval _h10 == u2978)).
;   r == s
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-173,35): st
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-173,35): Tm_ST
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(172,2-172,49): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(172,2-172,49): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(171,2-171,49): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(171,2-171,49): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(170,2-170,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(170,2-170,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(169,2-169,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(169,2-169,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): check_tot_bind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): Tm_TotBind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.snapshots_related] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x5 @x2))
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x9 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x8 @x4))
       (HasType
        @x10
        (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x11 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x10 @x3)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(143,57-173,27); use=Pulse.Lib.MonotonicGhostRef.fst(145,19-173,27)
      (or
       label_1
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(143,57-173,27); use=Pulse.Lib.MonotonicGhostRef.fst(145,19-173,27)
       (= @x2 @x5)))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.snapshots_related, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




(declare-fun Tm_refine_193966636d3fcbdff75ac7210c27e23d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
      (=
       (PulseCore.Preorder.curval
        U_zero
        @x2
        @x3
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; haseq for Tm_refine_193966636d3fcbdff75ac7210c27e23d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))






; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (u3132: t)
;   (v: t) (s: Pulse.Lib.MonotonicGhostRef.mref p) (__: Prims.squash (s == r)) (__: Prims.unit)
;   (_h8: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h8 /\ PulseCore.Preorder.curval _h8 == v))
;   (_h10: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h10 /\ PulseCore.Preorder.curval _h10 == u3132)) (__: Prims.unit).
;   Cons? _h10 /\ Cons? _h8
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(48,4-168,41): core_check_term
; check_slprop_with_core
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-173,35): st
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-173,35): Tm_ST
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(172,2-172,49): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(172,2-172,49): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(171,2-171,49): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(171,2-171,49): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(170,2-170,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(170,2-170,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(169,2-169,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(169,2-169,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): check_tot_bind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): Tm_TotBind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.snapshots_related] (...)’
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
      (@x11 Term)
      (@x12 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x5 @x2))
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x9 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x8 @x4))
       (HasType
        @x10
        (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x11 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x10 @x3))
       (HasType @x12 Prims.unit))
      ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(217,51-217,58)
      (and
       ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(217,51-217,58)
       (or
        label_1
        ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(217,51-217,58)
        (BoxBool_proj_0
         (Prims.uu___is_Cons
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x10))))
       ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(217,51-217,58)
       (or
        label_2
        ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(217,51-217,58)
        (BoxBool_proj_0
         (Prims.uu___is_Cons
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x8))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.snapshots_related, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)




(declare-fun Tm_refine_193966636d3fcbdff75ac7210c27e23d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
      (=
       (PulseCore.Preorder.curval
        U_zero
        @x2
        @x3
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; haseq for Tm_refine_193966636d3fcbdff75ac7210c27e23d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))








(declare-fun Tm_refine_422d27d9829ed51ddf485049a8195b66 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_422d27d9829ed51ddf485049a8195b66))
  :named refinement_kinding_Tm_refine_422d27d9829ed51ddf485049a8195b66))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
      (or
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-149,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-149,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
        (ApplyTT
         (ApplyTT
          @x2
          (PulseCore.Preorder.curval
           U_zero
           @x3
           @x2
           (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x3 @x2) @x4)))
         (PulseCore.Preorder.curval
          U_zero
          @x3
          @x2
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x3 @x2) @x5))))
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(150,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(150,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
        (ApplyTT
         (ApplyTT
          @x2
          (PulseCore.Preorder.curval
           U_zero
           @x3
           @x2
           (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x3 @x2) @x5)))
         (PulseCore.Preorder.curval
          U_zero
          @x3
          @x2
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x3 @x2) @x4)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_422d27d9829ed51ddf485049a8195b66))
  :named refinement_interpretation_Tm_refine_422d27d9829ed51ddf485049a8195b66))
; haseq for Tm_refine_422d27d9829ed51ddf485049a8195b66
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_422d27d9829ed51ddf485049a8195b66))
  :named haseqTm_refine_422d27d9829ed51ddf485049a8195b66))
; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (u3458: t)
;   (v: t) (s: Pulse.Lib.MonotonicGhostRef.mref p) (__: Prims.squash (s == r)) (__: Prims.unit)
;   (_h8: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h8 /\ PulseCore.Preorder.curval _h8 == v))
;   (_h10: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h10 /\ PulseCore.Preorder.curval _h10 == u3458)) (__: Prims.unit)
;   (__:
;   Prims.squash (p (PulseCore.Preorder.curval _h10) (PulseCore.Preorder.curval _h8) \/
;       p (PulseCore.Preorder.curval _h8) (PulseCore.Preorder.curval _h10))).
;   p u3458 v \/ p v u3458
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(175,2-175,19): check_return
; @Pulse.Lib.MonotonicGhostRef.fst(175,2-175,19): Tm_Return
; @Pulse.Lib.MonotonicGhostRef.fst(175,2-175,19): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(175,2-175,19): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(174,2-174,19): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(174,2-174,19): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(172,2-172,49): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(172,2-172,49): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(171,2-171,49): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(171,2-171,49): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(170,2-170,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(170,2-170,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(169,2-169,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(169,2-169,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): check_tot_bind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): Tm_TotBind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.snapshots_related] (...)’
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
      (@x11 Term)
      (@x12 Term)
      (@x13 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x5 @x2))
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x9 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x8 @x4))
       (HasType
        @x10
        (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x11 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x10 @x3))
       (HasType @x12 Prims.unit)
       (HasType @x13 (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x1 @x0 @x10 @x8)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,14); use=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,14)
      (or
       label_1
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,5); use=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,5)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,5); use=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,5)
        (ApplyTT (ApplyTT @x1 @x3) @x4))
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(164,13-164,14); use=Pulse.Lib.MonotonicGhostRef.fst(164,13-164,14)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(164,13-164,14); use=Pulse.Lib.MonotonicGhostRef.fst(164,13-164,14)
        (ApplyTT (ApplyTT @x1 @x4) @x3))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.snapshots_related, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)




(declare-fun Tm_refine_193966636d3fcbdff75ac7210c27e23d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
      (=
       (PulseCore.Preorder.curval
        U_zero
        @x2
        @x3
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; haseq for Tm_refine_193966636d3fcbdff75ac7210c27e23d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))








(declare-fun Tm_refine_422d27d9829ed51ddf485049a8195b66 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_422d27d9829ed51ddf485049a8195b66))
  :named refinement_kinding_Tm_refine_422d27d9829ed51ddf485049a8195b66))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
      (or
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-149,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-149,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
        (ApplyTT
         (ApplyTT
          @x2
          (PulseCore.Preorder.curval
           U_zero
           @x3
           @x2
           (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x3 @x2) @x4)))
         (PulseCore.Preorder.curval
          U_zero
          @x3
          @x2
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x3 @x2) @x5))))
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(150,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(150,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
        (ApplyTT
         (ApplyTT
          @x2
          (PulseCore.Preorder.curval
           U_zero
           @x3
           @x2
           (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x3 @x2) @x5)))
         (PulseCore.Preorder.curval
          U_zero
          @x3
          @x2
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x3 @x2) @x4)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_422d27d9829ed51ddf485049a8195b66))
  :named refinement_interpretation_Tm_refine_422d27d9829ed51ddf485049a8195b66))
; haseq for Tm_refine_422d27d9829ed51ddf485049a8195b66
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_422d27d9829ed51ddf485049a8195b66))
  :named haseqTm_refine_422d27d9829ed51ddf485049a8195b66))
(declare-fun Tm_refine_d16c708036e72c5ccd641b70723f822d (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,14); use=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d16c708036e72c5ccd641b70723f822d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d16c708036e72c5ccd641b70723f822d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d16c708036e72c5ccd641b70723f822d))
  :named refinement_kinding_Tm_refine_d16c708036e72c5ccd641b70723f822d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,14); use=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d16c708036e72c5ccd641b70723f822d @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,14); use=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,14)
      (or
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,5); use=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,5)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,5); use=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,5)
        (ApplyTT (ApplyTT @x2 @x3) @x4))
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(164,13-164,14); use=Pulse.Lib.MonotonicGhostRef.fst(164,13-164,14)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(164,13-164,14); use=Pulse.Lib.MonotonicGhostRef.fst(164,13-164,14)
        (ApplyTT (ApplyTT @x2 @x4) @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d16c708036e72c5ccd641b70723f822d @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_d16c708036e72c5ccd641b70723f822d))
  :named refinement_interpretation_Tm_refine_d16c708036e72c5ccd641b70723f822d))
; haseq for Tm_refine_d16c708036e72c5ccd641b70723f822d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,14); use=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d16c708036e72c5ccd641b70723f822d @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d16c708036e72c5ccd641b70723f822d @x0 @x1 @x2))))
    :qid haseqTm_refine_d16c708036e72c5ccd641b70723f822d))
  :named haseqTm_refine_d16c708036e72c5ccd641b70723f822d))
; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (u5657: t)
;   (v: t) (s: Pulse.Lib.MonotonicGhostRef.mref p) (__: Prims.squash (s == r)) (__: Prims.unit)
;   (_h8: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h8 /\ PulseCore.Preorder.curval _h8 == v))
;   (_h10: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h10 /\ PulseCore.Preorder.curval _h10 == u5657)) (__: Prims.unit)
;   (__:
;   Prims.squash (p (PulseCore.Preorder.curval _h10) (PulseCore.Preorder.curval _h8) \/
;       p (PulseCore.Preorder.curval _h8) (PulseCore.Preorder.curval _h10))) (__: Prims.unit)
;   (__: Prims.squash (p u5657 v \/ p v u5657)).
;   p u5657 v \/ p v u5657
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(175,2-175,19): check_return
; @Pulse.Lib.MonotonicGhostRef.fst(175,2-175,19): Tm_Return
; @Pulse.Lib.MonotonicGhostRef.fst(175,2-175,19): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(175,2-175,19): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(174,2-174,19): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(174,2-174,19): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(172,2-172,49): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(172,2-172,49): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(171,2-171,49): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(171,2-171,49): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(170,2-170,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(170,2-170,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(169,2-169,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(169,2-169,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): check_tot_bind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): Tm_TotBind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.snapshots_related] (...)’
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
      (@x11 Term)
      (@x12 Term)
      (@x13 Term)
      (@x14 Term)
      (@x15 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x5 @x2))
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x9 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x8 @x4))
       (HasType
        @x10
        (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x11 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x10 @x3))
       (HasType @x12 Prims.unit)
       (HasType @x13 (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x1 @x0 @x10 @x8))
       (HasType @x14 Prims.unit)
       (HasType @x15 (Tm_refine_d16c708036e72c5ccd641b70723f822d @x1 @x3 @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,14); use=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,14)
      (or
       label_1
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,5); use=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,5)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,5); use=Pulse.Lib.MonotonicGhostRef.fst(164,4-164,5)
        (ApplyTT (ApplyTT @x1 @x3) @x4))
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(164,13-164,14); use=Pulse.Lib.MonotonicGhostRef.fst(164,13-164,14)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(164,13-164,14); use=Pulse.Lib.MonotonicGhostRef.fst(164,13-164,14)
        (ApplyTT (ApplyTT @x1 @x4) @x3))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.snapshots_related, 8)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




(declare-fun Tm_refine_193966636d3fcbdff75ac7210c27e23d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
      (=
       (PulseCore.Preorder.curval
        U_zero
        @x2
        @x3
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; haseq for Tm_refine_193966636d3fcbdff75ac7210c27e23d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))








(declare-fun Tm_refine_422d27d9829ed51ddf485049a8195b66 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_422d27d9829ed51ddf485049a8195b66))
  :named refinement_kinding_Tm_refine_422d27d9829ed51ddf485049a8195b66))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
      (or
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-149,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-149,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
        (ApplyTT
         (ApplyTT
          @x2
          (PulseCore.Preorder.curval
           U_zero
           @x3
           @x2
           (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x3 @x2) @x4)))
         (PulseCore.Preorder.curval
          U_zero
          @x3
          @x2
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x3 @x2) @x5))))
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(150,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(150,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
        (ApplyTT
         (ApplyTT
          @x2
          (PulseCore.Preorder.curval
           U_zero
           @x3
           @x2
           (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x3 @x2) @x5)))
         (PulseCore.Preorder.curval
          U_zero
          @x3
          @x2
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x3 @x2) @x4)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_422d27d9829ed51ddf485049a8195b66))
  :named refinement_interpretation_Tm_refine_422d27d9829ed51ddf485049a8195b66))
; haseq for Tm_refine_422d27d9829ed51ddf485049a8195b66
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_422d27d9829ed51ddf485049a8195b66))
  :named haseqTm_refine_422d27d9829ed51ddf485049a8195b66))


; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (u7909: t)
;   (v: t) (s: Pulse.Lib.MonotonicGhostRef.mref p) (__: Prims.squash (s == r)) (__: Prims.unit)
;   (_h8: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h8 /\ PulseCore.Preorder.curval _h8 == v))
;   (_h10: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h10 /\ PulseCore.Preorder.curval _h10 == u7909)) (__: Prims.unit)
;   (__:
;   Prims.squash (p (PulseCore.Preorder.curval _h10) (PulseCore.Preorder.curval _h8) \/
;       p (PulseCore.Preorder.curval _h8) (PulseCore.Preorder.curval _h10))).
;   Cons? _h8 /\ PulseCore.Preorder.curval _h8 == v
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(175,2-175,19): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(175,2-175,19): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(174,2-174,19): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(174,2-174,19): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(172,2-172,49): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(172,2-172,49): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(171,2-171,49): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(171,2-171,49): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(170,2-170,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(170,2-170,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(169,2-169,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(169,2-169,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): check_tot_bind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): Tm_TotBind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.snapshots_related] (...)’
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
      (@x11 Term)
      (@x12 Term)
      (@x13 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x5 @x2))
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x9 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x8 @x4))
       (HasType
        @x10
        (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x11 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x10 @x3))
       (HasType @x12 Prims.unit)
       (HasType @x13 (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x1 @x0 @x10 @x8)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-175,19); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-175,19)
      (and
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46)
       (or
        label_1
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46)
        (BoxBool_proj_0
         (Prims.uu___is_Cons
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x8))))
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-175,19); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-175,19)
       (or
        label_2
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-175,19); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-175,19)
        (=
         (PulseCore.Preorder.curval
          U_zero
          @x0
          @x1
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x8))
         @x4))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.snapshots_related, 9)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




(declare-fun Tm_refine_193966636d3fcbdff75ac7210c27e23d (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_kinding_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        @x2
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
      (=
       (PulseCore.Preorder.curval
        U_zero
        @x2
        @x3
        (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x2 @x3) @x4))
       @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named refinement_interpretation_Tm_refine_193966636d3fcbdff75ac7210c27e23d))
; haseq for Tm_refine_193966636d3fcbdff75ac7210c27e23d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-169,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))
  :named haseqTm_refine_193966636d3fcbdff75ac7210c27e23d))








(declare-fun Tm_refine_422d27d9829ed51ddf485049a8195b66 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_422d27d9829ed51ddf485049a8195b66))
  :named refinement_kinding_Tm_refine_422d27d9829ed51ddf485049a8195b66))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
      (or
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-149,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-149,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
        (ApplyTT
         (ApplyTT
          @x2
          (PulseCore.Preorder.curval
           U_zero
           @x3
           @x2
           (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x3 @x2) @x4)))
         (PulseCore.Preorder.curval
          U_zero
          @x3
          @x2
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x3 @x2) @x5))))
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(150,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(150,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
        (ApplyTT
         (ApplyTT
          @x2
          (PulseCore.Preorder.curval
           U_zero
           @x3
           @x2
           (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x3 @x2) @x5)))
         (PulseCore.Preorder.curval
          U_zero
          @x3
          @x2
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x3 @x2) @x4)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_422d27d9829ed51ddf485049a8195b66))
  :named refinement_interpretation_Tm_refine_422d27d9829ed51ddf485049a8195b66))
; haseq for Tm_refine_422d27d9829ed51ddf485049a8195b66
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.MonotonicGhostRef.fst(149,4-150,5); use=Pulse.Lib.MonotonicGhostRef.fst(173,2-173,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_422d27d9829ed51ddf485049a8195b66))
  :named haseqTm_refine_422d27d9829ed51ddf485049a8195b66))


; Encoding query formula : forall (t: Type0) (p: FStar.Preorder.preorder t) (r: Pulse.Lib.MonotonicGhostRef.mref p) (u8126: t)
;   (v: t) (s: Pulse.Lib.MonotonicGhostRef.mref p) (__: Prims.squash (s == r)) (__: Prims.unit)
;   (_h8: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h8 /\ PulseCore.Preorder.curval _h8 == v))
;   (_h10: FStar.Ghost.erased (l: Prims.list t {PulseCore.Preorder.qhistory p l /\ Cons? l}))
;   (__: Prims.squash (Cons? _h10 /\ PulseCore.Preorder.curval _h10 == u8126)) (__: Prims.unit)
;   (__:
;   Prims.squash (p (PulseCore.Preorder.curval _h10) (PulseCore.Preorder.curval _h8) \/
;       p (PulseCore.Preorder.curval _h8) (PulseCore.Preorder.curval _h10))).
;   Cons? _h10 /\ PulseCore.Preorder.curval _h10 == u8126
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(174,2-174,19): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(174,2-174,19): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(173,2-175,20): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(172,2-172,49): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(172,2-172,49): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(171,2-171,49): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(171,2-171,49): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(170,2-170,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(170,2-170,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(169,2-169,21): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(169,2-169,21): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(168,2-168,42): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): check_tot_bind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): Tm_TotBind
; @Pulse.Lib.MonotonicGhostRef.fst(166,1-175,20): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.snapshots_related] (...)’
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
      (@x11 Term)
      (@x12 Term)
      (@x13 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x6 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x5 @x2))
       (HasType @x7 Prims.unit)
       (HasType @x8 (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x9 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x8 @x4))
       (HasType
        @x10
        (FStar.Ghost.erased U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1)))
       (HasType @x11 (Tm_refine_193966636d3fcbdff75ac7210c27e23d @x0 @x1 @x10 @x3))
       (HasType @x12 Prims.unit)
       (HasType @x13 (Tm_refine_422d27d9829ed51ddf485049a8195b66 @x1 @x0 @x10 @x8)))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-174,19); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-174,19)
      (and
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46)
       (or
        label_1
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-160,46)
        (BoxBool_proj_0
         (Prims.uu___is_Cons
          U_zero
          @x0
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x10))))
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-174,19); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-174,19)
       (or
        label_2
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(46,4-174,19); use=Pulse.Lib.MonotonicGhostRef.fst(46,4-174,19)
        (=
         (PulseCore.Preorder.curval
          U_zero
          @x0
          @x1
          (FStar.Ghost.reveal U_zero (Tm_refine_1dd25fd11f9b3fab4326e254ea2244b9 @x0 @x1) @x10))
         @x3))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.snapshots_related, 10)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)



; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (u1336: t)
;   (v: t)
;   (__: Prims.squash (p u1336 v))
;   (_h6: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred 1.0R u1336 _h6)).
;   PulseCore.Preorder.qhistory p (v :: _h6)
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(186,2-186,10): core_check_term_at_type
; @Pulse.Lib.MonotonicGhostRef.fst(186,2-186,51): st
; @Pulse.Lib.MonotonicGhostRef.fst(186,2-186,51): Tm_ST
; @Pulse.Lib.MonotonicGhostRef.fst(186,2-187,24): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(186,2-187,24): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(186,2-187,24): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(186,2-187,24): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(185,2-185,39): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(185,2-185,39): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(184,2-184,15): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(184,2-184,15): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(184,2-187,24): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.update] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Prims.squash (ApplyTT (ApplyTT @x1 @x3) @x4)))
       (HasType @x6 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          (BoxReal 1.0)
          @x3
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6)))))
      ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
      (or
       label_1
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
       (Valid
        ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
        (PulseCore.Preorder.qhistory
         U_zero
         @x0
         @x1
         (Prims.Cons
          U_zero
          @x0
          @x4
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.update, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)



; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (u1512: t)
;   (v: t)
;   (__: Prims.squash (p u1512 v))
;   (_h6: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred 1.0R u1512 _h6))
;   (__: Prims.unit).
;   Pulse.Lib.MonotonicGhostRef.pts_to_pred 1.0R v (v :: _h6)
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(187,2-187,23): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(187,2-187,23): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(186,2-187,24): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(186,2-187,24): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(186,2-187,24): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(186,2-187,24): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(185,2-185,39): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(185,2-185,39): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(184,2-184,15): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(184,2-184,15): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(184,2-187,24): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.update] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Prims.squash (ApplyTT (ApplyTT @x1 @x3) @x4)))
       (HasType @x6 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          (BoxReal 1.0)
          @x3
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))))
       (HasType @x8 Prims.unit))
      ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-187,23); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-187,23)
      (or
       label_1
       ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-187,23); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-187,23)
       (Valid
        ;; def=Pulse.Lib.MonotonicGhostRef.fst(16,4-187,23); use=Pulse.Lib.MonotonicGhostRef.fst(32,4-187,23)
        (Pulse.Lib.MonotonicGhostRef.pts_to_pred
         U_zero
         @x0
         @x1
         (BoxReal 1.0)
         @x4
         (Prims.Cons
          U_zero
          @x0
          @x4
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.update, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (t: Type0)
;   (p: FStar.Preorder.preorder t)
;   (r: Pulse.Lib.MonotonicGhostRef.mref p)
;   (u1593: t)
;   (v: t)
;   (__: Prims.squash (p u1593 v))
;   (_h6: FStar.Ghost.erased (h: PulseCore.Preorder.hist p {Cons? h}))
;   (__: Prims.squash (Pulse.Lib.MonotonicGhostRef.pts_to_pred 1.0R u1593 _h6))
;   (__: Prims.unit).
;   PulseCore.Preorder.qhistory p (v :: _h6) /\ Cons? (v :: _h6)
; Context: While encoding a query
; @Pulse.Lib.MonotonicGhostRef.fst(32,4-33,28): core_check_term
; @Pulse.Lib.MonotonicGhostRef.fst(32,4-33,28): check_intro_exists
; @Pulse.Lib.MonotonicGhostRef.fst(187,2-187,23): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(187,2-187,23): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(186,2-187,24): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(186,2-187,24): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(186,2-187,24): check_bind
; @Pulse.Lib.MonotonicGhostRef.fst(186,2-187,24): Tm_Bind
; @Pulse.Lib.MonotonicGhostRef.fst(185,2-185,39): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(185,2-185,39): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(184,2-184,15): check_assert
; @Pulse.Lib.MonotonicGhostRef.fst(184,2-184,15): Tm_ProofHintWithBinders
; @Pulse.Lib.MonotonicGhostRef.fst(184,2-187,24): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.MonotonicGhostRef.update] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Preorder.preorder U_zero @x0))
       (HasType @x2 (Pulse.Lib.MonotonicGhostRef.mref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Prims.squash (ApplyTT (ApplyTT @x1 @x3) @x4)))
       (HasType @x6 (FStar.Ghost.erased U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1)))
       (HasType
        @x7
        (Prims.squash
         (Pulse.Lib.MonotonicGhostRef.pts_to_pred
          U_zero
          @x0
          @x1
          (BoxReal 1.0)
          @x3
          (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6))))
       (HasType @x8 Prims.unit))
      ;; def=PulseCore.Preorder.fst(94,50-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(20,14-20,38)
      (and
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
       (or
        label_1
        ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
        (Valid
         ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
         (PulseCore.Preorder.qhistory
          U_zero
          @x0
          @x1
          (Prims.Cons
           U_zero
           @x0
           @x4
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6)))))
       ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(20,14-20,38)
       (or
        label_2
        ;; def=PulseCore.Preorder.fst(217,51-217,58); use=Pulse.Lib.MonotonicGhostRef.fst(20,14-20,38)
        (BoxBool_proj_0
         (Prims.uu___is_Cons
          U_zero
          @x0
          (Prims.Cons
           U_zero
           @x0
           @x4
           (FStar.Ghost.reveal U_zero (Tm_refine_d652d980115a9916ad1b8f63243a1637 @x0 @x1) @x6)))))))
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

; QUERY ID: (Pulse.Lib.MonotonicGhostRef.update, 3)
; STATUS: unsat
