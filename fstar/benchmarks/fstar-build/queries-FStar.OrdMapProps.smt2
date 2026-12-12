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

(declare-fun FStar.OrdMap.choose (Universe Term Term Term Term) Term)
(declare-fun FStar.OrdMap.cmp (Term) Term)
(declare-fun FStar.OrdMap.contains (Universe Term Term Term Term Term) Term)
(declare-fun FStar.OrdMap.empty (Universe Term Term Term) Term)
(declare-fun FStar.OrdMap.equal (Universe Term Term Term Term Term) Term)
(declare-fun FStar.OrdMap.ordmap (Universe Term Term Term) Term)
(declare-fun FStar.OrdMap.remove (Universe Term Term Term Term Term) Term)
(declare-fun FStar.OrdMap.select (Universe Term Term Term Term Term) Term)
(declare-fun FStar.OrdMap.size (Universe Term Term Term Term) Term)
(declare-fun FStar.OrdMap.total_order (Term Term) Term)
(declare-fun FStar.OrdMap.update (Universe Term Term Term Term Term Term) Term)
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
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___1
 (Universe Universe Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Pervasives.Native.__proj__Some__item__v (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.fst (Universe Universe Term Term Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.option (Universe Term) Term)
; token
(declare-fun FStar.Pervasives.Native.option@tok (Universe) Term)
(declare-fun FStar.Pervasives.Native.snd (Universe Universe Term Term Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.l_or (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5 (Term Term Term Term) Term)
(declare-fun Tm_abs_41df18bdc27f65559c03246730a77806 (Term Term Term) Term)
(declare-fun Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9 (Term Term Term) Term)
(declare-fun Tm_abs_5095a085bf07aa102711fdc794a10d40 (Term Term) Term)
(declare-fun Tm_abs_86c2232049ba98db42e8f6d360efe23f (Term Term) Term)
(declare-fun Tm_abs_899358da1b845bf0f36f70489dce0c1b (Term Term Term) Term)
(declare-fun Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857 (Term Term) Term)
; x: a -> Prims.GTot Prims.prop
(declare-fun Tm_arrow_81e65de2755319ee661cc1adc7d951e3 (Term) Term)
; _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e (Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb (Universe Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_934c4481f7588ba9d1f579f93b88abd0 (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
; interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e
;;; Fact-ids: Name FStar.List.Tot.Base.compare_of_bool; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(529,23-529,54); use=FStar.List.Tot.Base.fst(529,36-530,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x1))
     (and
      ;; def=FStar.List.Tot.Base.fst(529,23-529,54); use=FStar.List.Tot.Base.fst(529,36-530,19)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 @x1) (HasType @x3 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(529,23-529,54); use=FStar.List.Tot.Base.fst(529,36-530,19)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e))
; interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: Name FStar.Set.subset; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(49,13-49,14); use=FStar.Set.fsti(49,31-50,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1))
     (and
      ;; def=FStar.Set.fsti(49,13-49,14); use=FStar.Set.fsti(49,31-50,10)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Set_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1)))
    :qid FStar.Set_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named FStar.Set_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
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
; Equation for FStar.OrdMap.total_order
;;; Fact-ids: Name FStar.OrdMap.total_order; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fsti(21,5-21,16); use=FStar.OrdMap.fsti(21,5-21,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.OrdMap.total_order @x0 @x1)
     (Prims.l_and
      (Prims.l_and
       (Prims.l_Forall U_zero @x0 (Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857 @x0 @x1))
       (Prims.l_Forall U_zero @x0 (Tm_abs_86c2232049ba98db42e8f6d360efe23f @x0 @x1)))
      (Prims.l_Forall U_zero @x0 (Tm_abs_5095a085bf07aa102711fdc794a10d40 @x0 @x1))))
    :pattern ((FStar.OrdMap.total_order @x0 @x1))
    :qid defn_equation_FStar.OrdMap.total_order))
  :named defn_equation_FStar.OrdMap.total_order))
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
; Equation for FStar.OrdMap.cmp
;;; Fact-ids: Name FStar.OrdMap.cmp; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fsti(26,4-26,7); use=FStar.OrdMap.fsti(26,4-26,7)
  (forall ((@x0 Term))
   (! (= (FStar.OrdMap.cmp @x0) (Tm_refine_934c4481f7588ba9d1f579f93b88abd0 @x0))
    :pattern ((FStar.OrdMap.cmp @x0))
    :qid equation_FStar.OrdMap.cmp))
  :named equation_FStar.OrdMap.cmp))
; Equation for FStar.OrdMap.total_order
;;; Fact-ids: Name FStar.OrdMap.total_order; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fsti(21,5-21,16); use=FStar.OrdMap.fsti(21,5-21,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Valid (FStar.OrdMap.total_order @x0 @x1))
     ;; def=FStar.OrdMap.fsti(22,4-24,38); use=FStar.OrdMap.fsti(22,4-24,38)
     (and
      ;; def=FStar.OrdMap.fsti(22,4-22,53); use=FStar.OrdMap.fsti(22,4-22,53)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 @x0)
          (HasType @x3 @x0)
          ;; def=FStar.OrdMap.fsti(22,20-22,27); use=FStar.OrdMap.fsti(22,20-22,27)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x3))
          ;; def=FStar.OrdMap.fsti(22,31-22,38); use=FStar.OrdMap.fsti(22,31-22,38)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) @x2)))
         ;; def=FStar.OrdMap.fsti(22,45-22,52); use=FStar.OrdMap.fsti(22,45-22,52)
         (= @x2 @x3))
        :qid equation_FStar.OrdMap.total_order.1))
      ;; def=FStar.OrdMap.fsti(23,4-23,53); use=FStar.OrdMap.fsti(23,4-23,53)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 @x0)
          (HasType @x3 @x0)
          (HasType @x4 @x0)
          ;; def=FStar.OrdMap.fsti(23,22-23,29); use=FStar.OrdMap.fsti(23,22-23,29)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x3))
          ;; def=FStar.OrdMap.fsti(23,33-23,40); use=FStar.OrdMap.fsti(23,33-23,40)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) @x4)))
         ;; def=FStar.OrdMap.fsti(23,45-23,52); use=FStar.OrdMap.fsti(23,45-23,52)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x4)))
        :qid equation_FStar.OrdMap.total_order.2))
      ;; def=FStar.OrdMap.fsti(24,4-24,38); use=FStar.OrdMap.fsti(24,4-24,38)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 @x0) (HasType @x3 @x0))
         ;; def=FStar.OrdMap.fsti(24,19-24,37); use=FStar.OrdMap.fsti(24,19-24,37)
         (or
          ;; def=FStar.OrdMap.fsti(24,19-24,26); use=FStar.OrdMap.fsti(24,19-24,26)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x3))
          ;; def=FStar.OrdMap.fsti(24,30-24,37); use=FStar.OrdMap.fsti(24,30-24,37)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) @x2))))
        :qid equation_FStar.OrdMap.total_order.3))))
    :pattern ((FStar.OrdMap.total_order @x0 @x1))
    :qid equation_FStar.OrdMap.total_order))
  :named equation_FStar.OrdMap.total_order))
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
; Equation for FStar.Pervasives.Native.snd
;;; Fact-ids: Name FStar.Pervasives.Native.snd; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(58,4-58,7); use=FStar.Pervasives.Native.fst(58,4-58,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.Native.snd))
  :named equation_FStar.Pervasives.Native.snd))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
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
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_934c4481f7588ba9d1f579f93b88abd0
;;; Fact-ids: Name FStar.OrdMap.cmp; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fsti(26,21-26,60); use=FStar.OrdMap.fsti(26,21-26,60)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_934c4481f7588ba9d1f579f93b88abd0 @x0)))
     (Valid (Prims.hasEq U_zero (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_934c4481f7588ba9d1f579f93b88abd0 @x0))))
    :qid haseqTm_refine_934c4481f7588ba9d1f579f93b88abd0))
  :named haseqTm_refine_934c4481f7588ba9d1f579f93b88abd0))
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
; interpretation_Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(20,18-20,52); use=FStar.OrdSet.fsti(20,18-20,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5 @x1 @x2 @x3 @x4) @x0)
     (Prims.l_imp
      (Prims.l_and
       (Prims.b2t (ApplyTT (ApplyTT @x2 @x3) @x4))
       (Prims.b2t (ApplyTT (ApplyTT @x2 @x4) @x0)))
      (Prims.b2t (ApplyTT (ApplyTT @x2 @x3) @x0))))
    :pattern ((ApplyTT (Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5 @x1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5))
  :named interpretation_Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5))
; interpretation_Tm_abs_41df18bdc27f65559c03246730a77806
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(20,18-20,52); use=FStar.OrdSet.fsti(20,18-20,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_41df18bdc27f65559c03246730a77806 @x1 @x2 @x3) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5 @x1 @x2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_41df18bdc27f65559c03246730a77806 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_41df18bdc27f65559c03246730a77806))
  :named interpretation_Tm_abs_41df18bdc27f65559c03246730a77806))
; interpretation_Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(19,14-19,51); use=FStar.OrdSet.fsti(19,14-19,51)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9 @x1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.l_and
       (Prims.b2t (ApplyTT (ApplyTT @x2 @x3) @x0))
       (Prims.b2t (ApplyTT (ApplyTT @x2 @x0) @x3)))
      (Prims.b2t (Prims.op_Equality @x1 @x3 @x0))))
    :pattern ((ApplyTT (Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9))
  :named interpretation_Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9))
; interpretation_Tm_abs_5095a085bf07aa102711fdc794a10d40
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(21,15-21,37); use=FStar.OrdSet.fsti(21,15-21,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_5095a085bf07aa102711fdc794a10d40 @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_899358da1b845bf0f36f70489dce0c1b @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_5095a085bf07aa102711fdc794a10d40 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_5095a085bf07aa102711fdc794a10d40))
  :named interpretation_Tm_abs_5095a085bf07aa102711fdc794a10d40))
; interpretation_Tm_abs_86c2232049ba98db42e8f6d360efe23f
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(20,15-20,52); use=FStar.OrdSet.fsti(20,15-20,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_86c2232049ba98db42e8f6d360efe23f @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_41df18bdc27f65559c03246730a77806 @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_86c2232049ba98db42e8f6d360efe23f @x1 @x2) @x0))
    :qid interpretation_Tm_abs_86c2232049ba98db42e8f6d360efe23f))
  :named interpretation_Tm_abs_86c2232049ba98db42e8f6d360efe23f))
; interpretation_Tm_abs_899358da1b845bf0f36f70489dce0c1b
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(21,15-21,37); use=FStar.OrdSet.fsti(21,15-21,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_899358da1b845bf0f36f70489dce0c1b @x1 @x2 @x3) @x0)
     (Prims.l_or
      (Prims.b2t (ApplyTT (ApplyTT @x2 @x3) @x0))
      (Prims.b2t (ApplyTT (ApplyTT @x2 @x0) @x3))))
    :pattern ((ApplyTT (Tm_abs_899358da1b845bf0f36f70489dce0c1b @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_899358da1b845bf0f36f70489dce0c1b))
  :named interpretation_Tm_abs_899358da1b845bf0f36f70489dce0c1b))
; interpretation_Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(19,14-19,51); use=FStar.OrdSet.fsti(19,14-19,51)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857 @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9 @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857))
  :named interpretation_Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857))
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
; kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: Name FStar.Set.subset; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(49,13-49,14); use=FStar.Set.fsti(49,31-50,10)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
; kinding_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e
;;; Fact-ids: Name FStar.List.Tot.Base.compare_of_bool; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(529,23-529,54); use=FStar.List.Tot.Base.fst(529,36-530,19)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e))
  :named kinding_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e))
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
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(20,4-20,53); use=FStar.OrdSet.fsti(20,4-20,53)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_86c2232049ba98db42e8f6d360efe23f @x0 @x1)))
     ;; def=FStar.OrdSet.fsti(20,4-20,53); use=FStar.OrdSet.fsti(20,4-20,53)
     (forall ((@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x2 @x0)
         (HasType @x3 @x0)
         (HasType @x4 @x0)
         ;; def=FStar.OrdSet.fsti(20,22-20,29); use=FStar.OrdSet.fsti(20,22-20,29)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x3))
         ;; def=FStar.OrdSet.fsti(20,33-20,40); use=FStar.OrdSet.fsti(20,33-20,40)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) @x4)))
        ;; def=FStar.OrdSet.fsti(20,45-20,52); use=FStar.OrdSet.fsti(20,45-20,52)
        (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x4)))
       :qid l_quant_interp_13290f8ff6f17469666d3a46827e1429.1)))
    :pattern ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_86c2232049ba98db42e8f6d360efe23f @x0 @x1))))
    :qid l_quant_interp_13290f8ff6f17469666d3a46827e1429))
  :named l_quant_interp_13290f8ff6f17469666d3a46827e1429))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(19,3-19,52); use=FStar.OrdSet.fsti(19,3-19,52)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857 @x0 @x1)))
     ;; def=FStar.OrdSet.fsti(19,3-19,52); use=FStar.OrdSet.fsti(19,3-19,52)
     (forall ((@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x2 @x0)
         (HasType @x3 @x0)
         ;; def=FStar.OrdSet.fsti(19,19-19,26); use=FStar.OrdSet.fsti(19,19-19,26)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x3))
         ;; def=FStar.OrdSet.fsti(19,30-19,37); use=FStar.OrdSet.fsti(19,30-19,37)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) @x2)))
        ;; def=FStar.OrdSet.fsti(19,44-19,51); use=FStar.OrdSet.fsti(19,44-19,51)
        (= @x2 @x3))
       :qid l_quant_interp_749e2d4583c67c9a1e1aafd52ed0e018.1)))
    :pattern ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857 @x0 @x1))))
    :qid l_quant_interp_749e2d4583c67c9a1e1aafd52ed0e018))
  :named l_quant_interp_749e2d4583c67c9a1e1aafd52ed0e018))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(21,4-21,38); use=FStar.OrdSet.fsti(21,4-21,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_5095a085bf07aa102711fdc794a10d40 @x0 @x1)))
     ;; def=FStar.OrdSet.fsti(21,4-21,38); use=FStar.OrdSet.fsti(21,4-21,38)
     (forall ((@x2 Term) (@x3 Term))
      (! (implies
        (and (HasType @x2 @x0) (HasType @x3 @x0))
        ;; def=FStar.OrdSet.fsti(21,19-21,37); use=FStar.OrdSet.fsti(21,19-21,37)
        (or
         ;; def=FStar.OrdSet.fsti(21,19-21,26); use=FStar.OrdSet.fsti(21,19-21,26)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x3))
         ;; def=FStar.OrdSet.fsti(21,30-21,37); use=FStar.OrdSet.fsti(21,30-21,37)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) @x2))))
       :qid l_quant_interp_b0b7cd010609c2ecc697c95c1195ce87.1)))
    :pattern ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_5095a085bf07aa102711fdc794a10d40 @x0 @x1))))
    :qid l_quant_interp_b0b7cd010609c2ecc697c95c1195ce87))
  :named l_quant_interp_b0b7cd010609c2ecc697c95c1195ce87))
; Lemma: FStar.OrdMap.choose_empty
;;; Fact-ids: Name FStar.OrdMap.choose_empty; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1)))
     ;; def=FStar.OrdMap.fsti(127,51-128,79); use=FStar.OrdMap.fsti(127,51-128,79)
     (BoxBool_proj_0
      (FStar.Pervasives.Native.uu___is_None
       @u0
       (FStar.Pervasives.Native.tuple2 U_zero @u0 @x1 @x2)
       (FStar.OrdMap.choose @u0 @x1 @x2 @x3 (FStar.OrdMap.empty @u0 @x1 @x2 @x3)))))
    :pattern ((FStar.OrdMap.choose @u0 @x1 @x2 @x3 (FStar.OrdMap.empty @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.OrdMap.choose_empty))
  :named lemma_FStar.OrdMap.choose_empty))
; Lemma: FStar.OrdMap.choose_m
;;; Fact-ids: Name FStar.OrdMap.choose_m; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      ;; def=FStar.OrdMap.fsti(132,32-132,62); use=FStar.OrdMap.fsti(132,32-132,62)
      (not
       ;; def=FStar.OrdMap.fsti(132,35-132,61); use=FStar.OrdMap.fsti(132,35-132,61)
       (Valid
        ;; def=FStar.OrdMap.fsti(132,35-132,61); use=FStar.OrdMap.fsti(132,35-132,61)
        (FStar.OrdMap.equal @u0 @x1 @x2 @x3 @x4 (FStar.OrdMap.empty @u0 @x1 @x2 @x3)))))
     ;; def=FStar.OrdMap.fsti(133,30-138,111); use=FStar.OrdMap.fsti(133,30-138,111)
     (and
      ;; def=FStar.OrdMap.fsti(133,31-133,56); use=FStar.OrdMap.fsti(133,31-133,56)
      (BoxBool_proj_0
       (FStar.Pervasives.Native.uu___is_Some
        @u0
        (FStar.Pervasives.Native.tuple2 U_zero @u0 @x1 @x2)
        (FStar.OrdMap.choose @u0 @x1 @x2 @x3 @x4)))
      ;; def=FStar.OrdMap.fsti(134,32-135,74); use=FStar.OrdMap.fsti(134,32-135,74)
      (=
       (FStar.OrdMap.select
        @u0
        @x1
        @x2
        @x3
        (FStar.Pervasives.Native.fst
         U_zero
         @u0
         @x1
         @x2
         (FStar.Pervasives.Native.__proj__Some__item__v
          @u0
          (FStar.Pervasives.Native.tuple2 U_zero @u0 @x1 @x2)
          (FStar.OrdMap.choose @u0 @x1 @x2 @x3 @x4)))
        @x4)
       (FStar.Pervasives.Native.Some
        @u0
        @x2
        (FStar.Pervasives.Native.snd
         U_zero
         @u0
         @x1
         @x2
         (FStar.Pervasives.Native.__proj__Some__item__v
          @u0
          (FStar.Pervasives.Native.tuple2 U_zero @u0 @x1 @x2)
          (FStar.OrdMap.choose @u0 @x1 @x2 @x3 @x4)))))
      ;; def=FStar.OrdMap.fsti(136,32-138,110); use=FStar.OrdMap.fsti(136,32-138,110)
      (Valid
       ;; def=FStar.OrdMap.fsti(136,32-138,110); use=FStar.OrdMap.fsti(136,32-138,110)
       (FStar.OrdMap.equal
        @u0
        @x1
        @x2
        @x3
        @x4
        (FStar.OrdMap.update
         @u0
         @x1
         @x2
         @x3
         (FStar.Pervasives.Native.fst
          U_zero
          @u0
          @x1
          @x2
          (FStar.Pervasives.Native.__proj__Some__item__v
           @u0
           (FStar.Pervasives.Native.tuple2 U_zero @u0 @x1 @x2)
           (FStar.OrdMap.choose @u0 @x1 @x2 @x3 @x4)))
         (FStar.Pervasives.Native.snd
          U_zero
          @u0
          @x1
          @x2
          (FStar.Pervasives.Native.__proj__Some__item__v
           @u0
           (FStar.Pervasives.Native.tuple2 U_zero @u0 @x1 @x2)
           (FStar.OrdMap.choose @u0 @x1 @x2 @x3 @x4)))
         (FStar.OrdMap.remove
          @u0
          @x1
          @x2
          @x3
          (FStar.Pervasives.Native.fst
           U_zero
           @u0
           @x1
           @x2
           (FStar.Pervasives.Native.__proj__Some__item__v
            @u0
            (FStar.Pervasives.Native.tuple2 U_zero @u0 @x1 @x2)
            (FStar.OrdMap.choose @u0 @x1 @x2 @x3 @x4)))
          @x4))))))
    :pattern ((FStar.OrdMap.choose @u0 @x1 @x2 @x3 @x4))
    :qid lemma_FStar.OrdMap.choose_m))
  :named lemma_FStar.OrdMap.choose_m))
; Lemma: FStar.OrdMap.contains_empty
;;; Fact-ids: Name FStar.OrdMap.contains_empty; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 @x1))
     (not
      (BoxBool_proj_0
       (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 (FStar.OrdMap.empty @u0 @x1 @x2 @x3)))))
    :pattern ((FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 (FStar.OrdMap.empty @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.OrdMap.contains_empty))
  :named lemma_FStar.OrdMap.contains_empty))
; Lemma: FStar.OrdMap.contains_remove
;;; Fact-ids: Name FStar.OrdMap.contains_remove; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x1)
      (HasType @x6 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     ;; def=FStar.OrdMap.fsti(117,39-118,78); use=FStar.OrdMap.fsti(117,39-118,78)
     (=
      (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x5 @x6))
      (Prims.op_AmpAmp
       (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 @x6)
       (Prims.op_Negation (Prims.op_Equality @x1 @x4 @x5)))))
    :pattern
     ((FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x5 @x6)))
    :qid lemma_FStar.OrdMap.contains_remove))
  :named lemma_FStar.OrdMap.contains_remove))
; Lemma: FStar.OrdMap.contains_upd1
;;; Fact-ids: Name FStar.OrdMap.contains_upd1; Namespace FStar.OrdMap
(assert
 (! (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x2)
      (HasType @x6 @x1)
      (HasType @x7 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     ;; def=FStar.OrdMap.fsti(99,37-100,73); use=FStar.OrdMap.fsti(99,37-100,73)
     (=
      (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x6 (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x7))
      (Prims.op_BarBar
       (Prims.op_Equality @x1 @x4 @x6)
       (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x6 @x7))))
    :pattern
     ((FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x6 (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x7)))
    :qid lemma_FStar.OrdMap.contains_upd1))
  :named lemma_FStar.OrdMap.contains_upd1))
; Lemma: FStar.OrdMap.contains_upd2
;;; Fact-ids: Name FStar.OrdMap.contains_upd2; Namespace FStar.OrdMap
(assert
 (! (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x2)
      (HasType @x6 @x1)
      (HasType @x7 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      ;; def=FStar.OrdMap.fsti(106,38-106,46); use=FStar.OrdMap.fsti(106,38-106,46)
      (not
       ;; def=FStar.OrdMap.fsti(106,38-106,46); use=FStar.OrdMap.fsti(106,38-106,46)
       (= @x4 @x6)))
     ;; def=FStar.OrdMap.fsti(106,51-107,77); use=FStar.OrdMap.fsti(106,51-107,77)
     (=
      (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x6 (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x7))
      (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x6 @x7)))
    :pattern
     ((FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x6 (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x7)))
    :qid lemma_FStar.OrdMap.contains_upd2))
  :named lemma_FStar.OrdMap.contains_upd2))
; Lemma: FStar.OrdMap.eq_intro
;;; Fact-ids: Name FStar.OrdMap.eq_intro; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      (HasType @x5 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      ;; def=FStar.OrdMap.fsti(52,33-52,89); use=FStar.OrdMap.fsti(52,33-52,89)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         ;; def=FStar.OrdMap.fsti(52,44-52,88); use=FStar.OrdMap.fsti(52,44-52,88)
         (=
          (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x6 @x4)
          (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x6 @x5)))
        :qid lemma_FStar.OrdMap.eq_intro.1)))
     ;; def=FStar.OrdMap.fsti(53,31-53,44); use=FStar.OrdMap.fsti(53,31-53,44)
     (Valid
      ;; def=FStar.OrdMap.fsti(53,31-53,44); use=FStar.OrdMap.fsti(53,31-53,44)
      (FStar.OrdMap.equal @u0 @x1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.OrdMap.equal @u0 @x1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.OrdMap.eq_intro))
  :named lemma_FStar.OrdMap.eq_intro))
; Lemma: FStar.OrdMap.eq_lemma
;;; Fact-ids: Name FStar.OrdMap.eq_lemma; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      (HasType @x5 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      ;; def=FStar.OrdMap.fsti(57,33-57,46); use=FStar.OrdMap.fsti(57,33-57,46)
      (Valid
       ;; def=FStar.OrdMap.fsti(57,33-57,46); use=FStar.OrdMap.fsti(57,33-57,46)
       (FStar.OrdMap.equal @u0 @x1 @x2 @x3 @x4 @x5)))
     ;; def=FStar.OrdMap.fsti(58,31-58,41); use=FStar.OrdMap.fsti(58,31-58,41)
     (= @x4 @x5))
    :pattern ((FStar.OrdMap.equal @u0 @x1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.OrdMap.eq_lemma))
  :named lemma_FStar.OrdMap.eq_lemma))
; Lemma: FStar.OrdMap.eq_remove
;;; Fact-ids: Name FStar.OrdMap.eq_remove; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      (not (BoxBool_proj_0 (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 @x5))))
     ;; def=FStar.OrdMap.fsti(123,31-123,62); use=FStar.OrdMap.fsti(123,31-123,62)
     (Valid
      ;; def=FStar.OrdMap.fsti(123,31-123,62); use=FStar.OrdMap.fsti(123,31-123,62)
      (FStar.OrdMap.equal @u0 @x1 @x2 @x3 @x5 (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x4 @x5))))
    :pattern ((FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.OrdMap.eq_remove))
  :named lemma_FStar.OrdMap.eq_remove))
; Lemma: FStar.OrdMap.rem_upd
;;; Fact-ids: Name FStar.OrdMap.rem_upd; Namespace FStar.OrdMap
(assert
 (! (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x2)
      (HasType @x6 @x1)
      (HasType @x7 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      ;; def=FStar.OrdMap.fsti(180,50-180,58); use=FStar.OrdMap.fsti(180,50-180,58)
      (not
       ;; def=FStar.OrdMap.fsti(180,50-180,58); use=FStar.OrdMap.fsti(180,50-180,58)
       (= @x4 @x6)))
     ;; def=FStar.OrdMap.fsti(181,50-182,100); use=FStar.OrdMap.fsti(181,50-182,100)
     (Valid
      ;; def=FStar.OrdMap.fsti(181,50-182,100); use=FStar.OrdMap.fsti(181,50-182,100)
      (FStar.OrdMap.equal
       @u0
       @x1
       @x2
       @x3
       (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x6 @x7))
       (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x6 (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x7)))))
    :pattern
     ((FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x6 @x7)))
    :qid lemma_FStar.OrdMap.rem_upd))
  :named lemma_FStar.OrdMap.rem_upd))
; Lemma: FStar.OrdMap.sel_contains
;;; Fact-ids: Name FStar.OrdMap.sel_contains; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     ;; def=FStar.OrdMap.fsti(93,36-93,89); use=FStar.OrdMap.fsti(93,36-93,89)
     (=
      (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 @x5)
      (FStar.Pervasives.Native.uu___is_Some @u0 @x2 (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 @x5))))
    :pattern
     ((FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 @x5) (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.OrdMap.sel_contains))
  :named lemma_FStar.OrdMap.sel_contains))
; Lemma: FStar.OrdMap.sel_empty
;;; Fact-ids: Name FStar.OrdMap.sel_empty; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 @x1))
     ;; def=FStar.OrdMap.fsti(88,33-88,77); use=FStar.OrdMap.fsti(88,33-88,77)
     (=
      (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 (FStar.OrdMap.empty @u0 @x1 @x2 @x3))
      (FStar.Pervasives.Native.None @u0 @x2)))
    :pattern ((FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 (FStar.OrdMap.empty @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.OrdMap.sel_empty))
  :named lemma_FStar.OrdMap.sel_empty))
; Lemma: FStar.OrdMap.sel_rem1
;;; Fact-ids: Name FStar.OrdMap.sel_rem1; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     ;; def=FStar.OrdMap.fsti(169,48-170,77); use=FStar.OrdMap.fsti(169,48-170,77)
     (=
      (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x4 @x5))
      (FStar.Pervasives.Native.None @u0 @x2)))
    :pattern
     ((FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x4 @x5)))
    :qid lemma_FStar.OrdMap.sel_rem1))
  :named lemma_FStar.OrdMap.sel_rem1))
; Lemma: FStar.OrdMap.sel_rem2
;;; Fact-ids: Name FStar.OrdMap.sel_rem2; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x1)
      (HasType @x6 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      ;; def=FStar.OrdMap.fsti(174,49-174,57); use=FStar.OrdMap.fsti(174,49-174,57)
      (not
       ;; def=FStar.OrdMap.fsti(174,49-174,57); use=FStar.OrdMap.fsti(174,49-174,57)
       (= @x4 @x5)))
     ;; def=FStar.OrdMap.fsti(175,49-176,94); use=FStar.OrdMap.fsti(175,49-176,94)
     (=
      (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x5 (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x4 @x6))
      (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x5 @x6)))
    :pattern
     ((FStar.OrdMap.select @u0 @x1 @x2 @x3 @x5 (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x4 @x6)))
    :qid lemma_FStar.OrdMap.sel_rem2))
  :named lemma_FStar.OrdMap.sel_rem2))
; Lemma: FStar.OrdMap.sel_upd1
;;; Fact-ids: Name FStar.OrdMap.sel_upd1; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x2)
      (HasType @x6 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     ;; def=FStar.OrdMap.fsti(76,48-77,81); use=FStar.OrdMap.fsti(76,48-77,81)
     (=
      (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x6))
      (FStar.Pervasives.Native.Some @u0 @x2 @x5)))
    :pattern
     ((FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x6)))
    :qid lemma_FStar.OrdMap.sel_upd1))
  :named lemma_FStar.OrdMap.sel_upd1))
; Lemma: FStar.OrdMap.sel_upd2
;;; Fact-ids: Name FStar.OrdMap.sel_upd2; Namespace FStar.OrdMap
(assert
 (! (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x2)
      (HasType @x6 @x1)
      (HasType @x7 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      ;; def=FStar.OrdMap.fsti(82,33-82,41); use=FStar.OrdMap.fsti(82,33-82,41)
      (not
       ;; def=FStar.OrdMap.fsti(82,33-82,41); use=FStar.OrdMap.fsti(82,33-82,41)
       (= @x4 @x6)))
     ;; def=FStar.OrdMap.fsti(82,46-83,71); use=FStar.OrdMap.fsti(82,46-83,71)
     (=
      (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x6 (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x7))
      (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x6 @x7)))
    :pattern
     ((FStar.OrdMap.select @u0 @x1 @x2 @x3 @x6 (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x7)))
    :qid lemma_FStar.OrdMap.sel_upd2))
  :named lemma_FStar.OrdMap.sel_upd2))
; Lemma: FStar.OrdMap.size_empty
;;; Fact-ids: Name FStar.OrdMap.size_empty; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1)))
     ;; def=FStar.OrdMap.fsti(143,34-143,70); use=FStar.OrdMap.fsti(143,34-143,70)
     (= (FStar.OrdMap.size @u0 @x1 @x2 @x3 (FStar.OrdMap.empty @u0 @x1 @x2 @x3)) (BoxInt 0)))
    :pattern ((FStar.OrdMap.size @u0 @x1 @x2 @x3 (FStar.OrdMap.empty @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.OrdMap.size_empty))
  :named lemma_FStar.OrdMap.size_empty))
; Lemma: FStar.OrdMap.size_remove
;;; Fact-ids: Name FStar.OrdMap.size_remove; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      ;; def=FStar.OrdMap.fsti(147,35-147,58); use=FStar.OrdMap.fsti(147,35-147,58)
      (BoxBool_proj_0 (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 @x5)))
     ;; def=FStar.OrdMap.fsti(148,34-148,93); use=FStar.OrdMap.fsti(148,34-148,93)
     (=
      (FStar.OrdMap.size @u0 @x1 @x2 @x3 @x5)
      (Prims.op_Addition
       (FStar.OrdMap.size @u0 @x1 @x2 @x3 (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x4 @x5))
       (BoxInt 1))))
    :pattern ((FStar.OrdMap.size @u0 @x1 @x2 @x3 (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x4 @x5)))
    :qid lemma_FStar.OrdMap.size_remove))
  :named lemma_FStar.OrdMap.size_remove))
; Lemma: FStar.OrdMap.upd_order
;;; Fact-ids: Name FStar.OrdMap.upd_order; Namespace FStar.OrdMap
(assert
 (! (forall
    ((@u0 Universe)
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
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x2)
      (HasType @x6 @x1)
      (HasType @x7 @x2)
      (HasType @x8 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      ;; def=FStar.OrdMap.fsti(63,34-63,44); use=FStar.OrdMap.fsti(63,34-63,44)
      (not
       ;; def=FStar.OrdMap.fsti(63,34-63,44); use=FStar.OrdMap.fsti(63,34-63,44)
       (= @x4 @x6)))
     ;; def=FStar.OrdMap.fsti(64,32-65,87); use=FStar.OrdMap.fsti(64,32-65,87)
     (Valid
      ;; def=FStar.OrdMap.fsti(64,32-65,87); use=FStar.OrdMap.fsti(64,32-65,87)
      (FStar.OrdMap.equal
       @u0
       @x1
       @x2
       @x3
       (FStar.OrdMap.update
        @u0
        @x1
        @x2
        @x3
        @x4
        @x5
        (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x6 @x7 @x8))
       (FStar.OrdMap.update
        @u0
        @x1
        @x2
        @x3
        @x6
        @x7
        (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x8)))))
    :pattern
     ((FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x6 @x7 @x8)))
    :qid lemma_FStar.OrdMap.upd_order))
  :named lemma_FStar.OrdMap.upd_order))
; Lemma: FStar.OrdMap.upd_same_k
;;; Fact-ids: Name FStar.OrdMap.upd_same_k; Namespace FStar.OrdMap
(assert
 (! (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x2)
      (HasType @x6 @x2)
      (HasType @x7 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     ;; def=FStar.OrdMap.fsti(71,33-72,29); use=FStar.OrdMap.fsti(71,33-72,29)
     (Valid
      ;; def=FStar.OrdMap.fsti(71,33-72,29); use=FStar.OrdMap.fsti(71,33-72,29)
      (FStar.OrdMap.equal
       @u0
       @x1
       @x2
       @x3
       (FStar.OrdMap.update
        @u0
        @x1
        @x2
        @x3
        @x4
        @x5
        (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x6 @x7))
       (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x7))))
    :pattern
     ((FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x6 @x7)))
    :qid lemma_FStar.OrdMap.upd_same_k))
  :named lemma_FStar.OrdMap.upd_same_k))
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
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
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
;;; Fact-ids: Name FStar.OrdMap.cmp; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fsti(26,21-26,60); use=FStar.OrdMap.fsti(26,21-26,60)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_934c4481f7588ba9d1f579f93b88abd0 @x2))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x2))
      ;; def=FStar.OrdMap.fsti(26,44-26,59); use=FStar.OrdMap.fsti(26,44-26,59)
      (Valid
       ;; def=FStar.OrdMap.fsti(26,44-26,59); use=FStar.OrdMap.fsti(26,44-26,59)
       (FStar.OrdMap.total_order @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_934c4481f7588ba9d1f579f93b88abd0 @x2)))
    :qid refinement_interpretation_Tm_refine_934c4481f7588ba9d1f579f93b88abd0))
  :named refinement_interpretation_Tm_refine_934c4481f7588ba9d1f579f93b88abd0))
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
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
  :named refinement_kinding_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name FStar.OrdMap.cmp; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fsti(26,21-26,60); use=FStar.OrdMap.fsti(26,21-26,60)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_934c4481f7588ba9d1f579f93b88abd0 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_934c4481f7588ba9d1f579f93b88abd0 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_934c4481f7588ba9d1f579f93b88abd0))
  :named refinement_kinding_Tm_refine_934c4481f7588ba9d1f579f93b88abd0))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.choose; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fsti(43,4-43,10); use=FStar.OrdMap.fsti(43,4-43,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     (HasType
      (FStar.OrdMap.choose @u0 @x1 @x2 @x3 @x4)
      (FStar.Pervasives.Native.option @u0 (FStar.Pervasives.Native.tuple2 U_zero @u0 @x1 @x2))))
    :pattern ((FStar.OrdMap.choose @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.OrdMap.choose))
  :named typing_FStar.OrdMap.choose))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.cmp; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fsti(26,4-26,7); use=FStar.OrdMap.fsti(26,4-26,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.eqtype) (HasType (FStar.OrdMap.cmp @x0) (Tm_type U_zero)))
    :pattern ((FStar.OrdMap.cmp @x0))
    :qid typing_FStar.OrdMap.cmp))
  :named typing_FStar.OrdMap.cmp))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.contains; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fsti(36,4-36,12); use=FStar.OrdMap.fsti(36,4-36,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     (HasType (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 @x5) Prims.bool))
    :pattern ((FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.OrdMap.contains))
  :named typing_FStar.OrdMap.contains))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.empty; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fsti(30,4-30,9); use=FStar.OrdMap.fsti(30,4-30,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1)))
     (HasType (FStar.OrdMap.empty @u0 @x1 @x2 @x3) (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
    :pattern ((FStar.OrdMap.empty @u0 @x1 @x2 @x3))
    :qid typing_FStar.OrdMap.empty))
  :named typing_FStar.OrdMap.empty))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.equal; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fsti(49,4-49,9); use=FStar.OrdMap.fsti(49,4-49,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      (HasType @x5 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     (HasType (FStar.OrdMap.equal @u0 @x1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((FStar.OrdMap.equal @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.OrdMap.equal))
  :named typing_FStar.OrdMap.equal))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.ordmap; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fsti(28,4-28,10); use=FStar.OrdMap.fsti(28,4-28,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1)))
     (HasType (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :pattern ((FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
    :qid typing_FStar.OrdMap.ordmap))
  :named typing_FStar.OrdMap.ordmap))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.remove; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fsti(41,4-41,10); use=FStar.OrdMap.fsti(41,4-41,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     (HasType (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x4 @x5) (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
    :pattern ((FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.OrdMap.remove))
  :named typing_FStar.OrdMap.remove))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.select; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fsti(32,4-32,10); use=FStar.OrdMap.fsti(32,4-32,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     (HasType (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 @x5) (FStar.Pervasives.Native.option @u0 @x2)))
    :pattern ((FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.OrdMap.select))
  :named typing_FStar.OrdMap.select))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.size; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fsti(46,4-46,8); use=FStar.OrdMap.fsti(46,4-46,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     (HasType (FStar.OrdMap.size @u0 @x1 @x2 @x3 @x4) Prims.nat))
    :pattern ((FStar.OrdMap.size @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.OrdMap.size))
  :named typing_FStar.OrdMap.size))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.total_order; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fsti(21,5-21,16); use=FStar.OrdMap.fsti(21,5-21,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x0)))
     (HasType (FStar.OrdMap.total_order @x0 @x1) Prims.prop))
    :pattern ((FStar.OrdMap.total_order @x0 @x1))
    :qid typing_FStar.OrdMap.total_order))
  :named typing_FStar.OrdMap.total_order))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.update; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fsti(34,4-34,10); use=FStar.OrdMap.fsti(34,4-34,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdMap.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x2)
      (HasType @x6 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     (HasType
      (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x6)
      (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
    :pattern ((FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.OrdMap.update))
  :named typing_FStar.OrdMap.update))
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
;;; Fact-ids: Name FStar.Pervasives.Native.snd; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(58,4-58,7); use=FStar.Pervasives.Native.fst(58,4-58,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4) @x3))
    :pattern ((FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.snd))
  :named typing_FStar.Pervasives.Native.snd))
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
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.op_Negation @x0) Prims.bool))
    :pattern ((Prims.op_Negation @x0))
    :qid typing_Prims.op_Negation))
  :named typing_Prims.op_Negation))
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
; typing_Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(20,18-20,52); use=FStar.OrdSet.fsti(20,18-20,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5 @x0 @x1 @x2 @x3)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5 @x0 @x1 @x2 @x3))
    :qid typing_Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5))
  :named typing_Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5))
; typing_Tm_abs_41df18bdc27f65559c03246730a77806
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(20,18-20,52); use=FStar.OrdSet.fsti(20,18-20,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_41df18bdc27f65559c03246730a77806 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_41df18bdc27f65559c03246730a77806 @x0 @x1 @x2))
    :qid typing_Tm_abs_41df18bdc27f65559c03246730a77806))
  :named typing_Tm_abs_41df18bdc27f65559c03246730a77806))
; typing_Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(19,14-19,51); use=FStar.OrdSet.fsti(19,14-19,51)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9 @x0 @x1 @x2))
    :qid typing_Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9))
  :named typing_Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9))
; typing_Tm_abs_5095a085bf07aa102711fdc794a10d40
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(21,15-21,37); use=FStar.OrdSet.fsti(21,15-21,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_5095a085bf07aa102711fdc794a10d40 @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_5095a085bf07aa102711fdc794a10d40 @x0 @x1))
    :qid typing_Tm_abs_5095a085bf07aa102711fdc794a10d40))
  :named typing_Tm_abs_5095a085bf07aa102711fdc794a10d40))
; typing_Tm_abs_86c2232049ba98db42e8f6d360efe23f
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(20,15-20,52); use=FStar.OrdSet.fsti(20,15-20,52)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_86c2232049ba98db42e8f6d360efe23f @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_86c2232049ba98db42e8f6d360efe23f @x0 @x1))
    :qid typing_Tm_abs_86c2232049ba98db42e8f6d360efe23f))
  :named typing_Tm_abs_86c2232049ba98db42e8f6d360efe23f))
; typing_Tm_abs_899358da1b845bf0f36f70489dce0c1b
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(21,15-21,37); use=FStar.OrdSet.fsti(21,15-21,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_899358da1b845bf0f36f70489dce0c1b @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_899358da1b845bf0f36f70489dce0c1b @x0 @x1 @x2))
    :qid typing_Tm_abs_899358da1b845bf0f36f70489dce0c1b))
  :named typing_Tm_abs_899358da1b845bf0f36f70489dce0c1b))
; typing_Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(19,14-19,51); use=FStar.OrdSet.fsti(19,14-19,51)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857 @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857 @x0 @x1))
    :qid typing_Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857))
  :named typing_Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857))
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
(declare-fun uu___337 () Universe)
; universe local constant
(declare-fun uu___336 () Universe)
; k : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_2 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_2
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_2 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_2))
; v : Type (Type)
(declare-fun x_d25a10fec8201d80077e8494cb305368_3 () Term)
; binder_x_d25a10fec8201d80077e8494cb305368_3
;;; Fact-ids: 
(assert
 (! (HasType x_d25a10fec8201d80077e8494cb305368_3 (Tm_type uu___337))
  :named binder_x_d25a10fec8201d80077e8494cb305368_3))
; t : Type (Type)
(declare-fun x_854d073439708d96a24731b8c5ad390e_4 () Term)
; binder_x_854d073439708d96a24731b8c5ad390e_4
;;; Fact-ids: 
(assert
 (! (HasType x_854d073439708d96a24731b8c5ad390e_4 (Tm_type uu___336))
  :named binder_x_854d073439708d96a24731b8c5ad390e_4))
; f : FStar.OrdMap.cmp k (FStar.OrdMap.cmp k)
(declare-fun x_db2cd789b023eeccbb0b327fc82c73ad_5 () Term)
; binder_x_db2cd789b023eeccbb0b327fc82c73ad_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_db2cd789b023eeccbb0b327fc82c73ad_5
   (FStar.OrdMap.cmp x_9cd1733a5204f989dbb2f01d5984df93_2))
  :named binder_x_db2cd789b023eeccbb0b327fc82c73ad_5))
; g : _: k -> _: v -> _: t -> t (_: k -> _: v -> _: t -> t)
(declare-fun x_5d4cde8cce7cd3d2f1f450e4fd188a68_6 () Term)
; _: k -> _: v -> _: t -> t
(declare-fun Tm_arrow_9328301bc2ddcbe255cef7253fb6c6a8 (Universe Universe) Term)
; kinding_Tm_arrow_9328301bc2ddcbe255cef7253fb6c6a8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMapProps.fst(22,14-22,21); use=FStar.OrdMapProps.fst(22,14-22,21)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_9328301bc2ddcbe255cef7253fb6c6a8 @u0 @u1) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_9328301bc2ddcbe255cef7253fb6c6a8 @u0 @u1) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_9328301bc2ddcbe255cef7253fb6c6a8))
  :named kinding_Tm_arrow_9328301bc2ddcbe255cef7253fb6c6a8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMapProps.fst(22,14-22,21); use=FStar.OrdMapProps.fst(22,14-22,21)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9328301bc2ddcbe255cef7253fb6c6a8 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9328301bc2ddcbe255cef7253fb6c6a8 @u2 @u3)))
    :qid FStar.OrdMapProps_pre_typing_Tm_arrow_9328301bc2ddcbe255cef7253fb6c6a8))
  :named FStar.OrdMapProps_pre_typing_Tm_arrow_9328301bc2ddcbe255cef7253fb6c6a8))
; interpretation_Tm_arrow_9328301bc2ddcbe255cef7253fb6c6a8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMapProps.fst(22,14-22,21); use=FStar.OrdMapProps.fst(22,14-22,21)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9328301bc2ddcbe255cef7253fb6c6a8 @u1 @u2))
     (and
      ;; def=FStar.OrdMapProps.fst(22,14-22,21); use=FStar.OrdMapProps.fst(22,14-22,21)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 x_9cd1733a5204f989dbb2f01d5984df93_2)
          (HasType @x4 x_d25a10fec8201d80077e8494cb305368_3)
          (HasType @x5 x_854d073439708d96a24731b8c5ad390e_4))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) x_854d073439708d96a24731b8c5ad390e_4))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.OrdMapProps_interpretation_Tm_arrow_9328301bc2ddcbe255cef7253fb6c6a8.1))
      (IsTotFun @x0)
      ;; def=FStar.OrdMapProps.fst(22,14-22,21); use=FStar.OrdMapProps.fst(22,14-22,21)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 x_9cd1733a5204f989dbb2f01d5984df93_2) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.OrdMapProps_interpretation_Tm_arrow_9328301bc2ddcbe255cef7253fb6c6a8.2))
      ;; def=FStar.OrdMapProps.fst(22,14-22,21); use=FStar.OrdMapProps.fst(22,14-22,21)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 x_9cd1733a5204f989dbb2f01d5984df93_2)
          (HasType @x4 x_d25a10fec8201d80077e8494cb305368_3))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.OrdMapProps_interpretation_Tm_arrow_9328301bc2ddcbe255cef7253fb6c6a8.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9328301bc2ddcbe255cef7253fb6c6a8 @u1 @u2)))
    :qid FStar.OrdMapProps_interpretation_Tm_arrow_9328301bc2ddcbe255cef7253fb6c6a8))
  :named FStar.OrdMapProps_interpretation_Tm_arrow_9328301bc2ddcbe255cef7253fb6c6a8))
; binder_x_5d4cde8cce7cd3d2f1f450e4fd188a68_6
;;; Fact-ids: 
(assert
 (! (HasType
   x_5d4cde8cce7cd3d2f1f450e4fd188a68_6
   (Tm_arrow_9328301bc2ddcbe255cef7253fb6c6a8 uu___337 uu___336))
  :named binder_x_5d4cde8cce7cd3d2f1f450e4fd188a68_6))
; m : FStar.OrdMap.ordmap k v f (FStar.OrdMap.ordmap k v f)
(declare-fun x_99f2d376ec941fdcb59cb90831b05dcc_7 () Term)
; binder_x_99f2d376ec941fdcb59cb90831b05dcc_7
;;; Fact-ids: 
(assert
 (! (HasType
   x_99f2d376ec941fdcb59cb90831b05dcc_7
   (FStar.OrdMap.ordmap
    uu___337
    x_9cd1733a5204f989dbb2f01d5984df93_2
    x_d25a10fec8201d80077e8494cb305368_3
    x_db2cd789b023eeccbb0b327fc82c73ad_5))
  :named binder_x_99f2d376ec941fdcb59cb90831b05dcc_7))
; a : t (t)
(declare-fun x_33229513323689c5a168d7270913a9c4_8 () Term)
; binder_x_33229513323689c5a168d7270913a9c4_8
;;; Fact-ids: 
(assert
 (! (HasType x_33229513323689c5a168d7270913a9c4_8 x_854d073439708d96a24731b8c5ad390e_4)
  :named binder_x_33229513323689c5a168d7270913a9c4_8))
; _: k -> _: v -> _: a -> a
(declare-fun Tm_arrow_f141781187bed94f00a373bf489f6a4e (Term Term Term Universe Universe) Term)
; kinding_Tm_arrow_f141781187bed94f00a373bf489f6a4e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMapProps.fst(20,11-20,36); use=FStar.OrdMapProps.fst(20,58-20,78)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (HasType
     (Tm_arrow_f141781187bed94f00a373bf489f6a4e @x0 @x1 @x2 @u3 @u4)
     (Tm_type (U_max @u4 @u3)))
    :pattern
     ((HasType
       (Tm_arrow_f141781187bed94f00a373bf489f6a4e @x0 @x1 @x2 @u3 @u4)
       (Tm_type (U_max @u4 @u3))))
    :qid kinding_Tm_arrow_f141781187bed94f00a373bf489f6a4e))
  :named kinding_Tm_arrow_f141781187bed94f00a373bf489f6a4e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMapProps.fst(20,11-20,36); use=FStar.OrdMapProps.fst(20,58-20,78)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe) (@u6 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f141781187bed94f00a373bf489f6a4e @x2 @x3 @x4 @u5 @u6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f141781187bed94f00a373bf489f6a4e @x2 @x3 @x4 @u5 @u6)))
    :qid FStar.OrdMapProps_pre_typing_Tm_arrow_f141781187bed94f00a373bf489f6a4e))
  :named FStar.OrdMapProps_pre_typing_Tm_arrow_f141781187bed94f00a373bf489f6a4e))
; interpretation_Tm_arrow_f141781187bed94f00a373bf489f6a4e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMapProps.fst(20,11-20,36); use=FStar.OrdMapProps.fst(20,58-20,78)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f141781187bed94f00a373bf489f6a4e @x1 @x2 @x3 @u4 @u5))
     (and
      ;; def=FStar.OrdMapProps.fst(20,11-20,36); use=FStar.OrdMapProps.fst(20,58-20,78)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x6 @x1) (HasType @x7 @x2) (HasType @x8 @x3))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8) @x3))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8))
        :qid FStar.OrdMapProps_interpretation_Tm_arrow_f141781187bed94f00a373bf489f6a4e.1))
      (IsTotFun @x0)
      ;; def=FStar.OrdMapProps.fst(20,11-20,36); use=FStar.OrdMapProps.fst(20,58-20,78)
      (forall ((@x6 Term))
       (! (implies (HasType @x6 @x1) (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.OrdMapProps_interpretation_Tm_arrow_f141781187bed94f00a373bf489f6a4e.2))
      ;; def=FStar.OrdMapProps.fst(20,11-20,36); use=FStar.OrdMapProps.fst(20,58-20,78)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x6 @x1) (HasType @x7 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid FStar.OrdMapProps_interpretation_Tm_arrow_f141781187bed94f00a373bf489f6a4e.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f141781187bed94f00a373bf489f6a4e @x1 @x2 @x3 @u4 @u5)))
    :qid FStar.OrdMapProps_interpretation_Tm_arrow_f141781187bed94f00a373bf489f6a4e))
  :named FStar.OrdMapProps_interpretation_Tm_arrow_f141781187bed94f00a373bf489f6a4e))
(declare-fun
 Tm_refine_c7577c1ad1012faf3d6fc3205006a186
 (Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMapProps.fst(23,2-26,33); use=FStar.OrdMapProps.fst(23,2-26,33)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_c7577c1ad1012faf3d6fc3205006a186 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type @u1))
    :pattern
     ((HasType
       (Tm_refine_c7577c1ad1012faf3d6fc3205006a186 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type @u1)))
    :qid refinement_kinding_Tm_refine_c7577c1ad1012faf3d6fc3205006a186))
  :named refinement_kinding_Tm_refine_c7577c1ad1012faf3d6fc3205006a186))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMapProps.fst(23,2-26,33); use=FStar.OrdMapProps.fst(23,2-26,33)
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
     (HasTypeFuel @u0 @x1 (Tm_refine_c7577c1ad1012faf3d6fc3205006a186 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 @x8)
      ;; def=FStar.OrdMapProps.fst(23,2-26,33); use=FStar.OrdMapProps.fst(23,2-26,33)
      ;; def=FStar.OrdMapProps.fst(23,2-26,33); use=FStar.OrdMapProps.fst(23,2-26,33)
      (Valid
       ;; def=FStar.OrdMapProps.fst(23,2-26,33); use=FStar.OrdMapProps.fst(23,2-26,33)
       (Prims.precedes
        U_zero
        U_zero
        Prims.nat
        Prims.nat
        (FStar.OrdMap.size @u2 @x4 @x5 @x6 @x7)
        (FStar.OrdMap.size
         @u2
         x_9cd1733a5204f989dbb2f01d5984df93_2
         x_d25a10fec8201d80077e8494cb305368_3
         x_db2cd789b023eeccbb0b327fc82c73ad_5
         x_99f2d376ec941fdcb59cb90831b05dcc_7)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_c7577c1ad1012faf3d6fc3205006a186 @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_c7577c1ad1012faf3d6fc3205006a186))
  :named refinement_interpretation_Tm_refine_c7577c1ad1012faf3d6fc3205006a186))
; haseq for Tm_refine_c7577c1ad1012faf3d6fc3205006a186
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMapProps.fst(23,2-26,33); use=FStar.OrdMapProps.fst(23,2-26,33)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq @u1 (Tm_refine_c7577c1ad1012faf3d6fc3205006a186 @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq @u1 @x6)))
    :pattern
     ((Valid
       (Prims.hasEq @u1 (Tm_refine_c7577c1ad1012faf3d6fc3205006a186 @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_c7577c1ad1012faf3d6fc3205006a186))
  :named haseqTm_refine_c7577c1ad1012faf3d6fc3205006a186))
(declare-fun FStar.OrdMapProps.fold (Universe Universe Term Term Term Term Term Term Term) Term)


; _: (_: k -> _: v -> _: a -> a) -> m: ordmap k v f -> _: _: a{size m << size m} -> Tot a
(declare-fun Tm_arrow_04a3194902f21a56251ae1b6d675ec85 (Universe Universe) Term)
; kinding_Tm_arrow_04a3194902f21a56251ae1b6d675ec85
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMapProps.fst(20,11-26,33); use=FStar.OrdMapProps.fst(20,58-26,33)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_04a3194902f21a56251ae1b6d675ec85 @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_04a3194902f21a56251ae1b6d675ec85 @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_04a3194902f21a56251ae1b6d675ec85))
  :named kinding_Tm_arrow_04a3194902f21a56251ae1b6d675ec85))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMapProps.fst(20,11-26,33); use=FStar.OrdMapProps.fst(20,58-26,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_04a3194902f21a56251ae1b6d675ec85 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_04a3194902f21a56251ae1b6d675ec85 @u2 @u3)))
    :qid FStar.OrdMapProps_pre_typing_Tm_arrow_04a3194902f21a56251ae1b6d675ec85))
  :named FStar.OrdMapProps_pre_typing_Tm_arrow_04a3194902f21a56251ae1b6d675ec85))
; interpretation_Tm_arrow_04a3194902f21a56251ae1b6d675ec85
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMapProps.fst(20,11-26,33); use=FStar.OrdMapProps.fst(20,58-26,33)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_04a3194902f21a56251ae1b6d675ec85 @u1 @u2))
     (and
      ;; def=FStar.OrdMapProps.fst(20,11-26,33); use=FStar.OrdMapProps.fst(20,58-26,33)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x3 Prims.eqtype)
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (FStar.OrdMap.cmp @x3))
          (HasType @x7 (Tm_arrow_f141781187bed94f00a373bf489f6a4e @x3 @x4 @x5 @u1 @u2))
          (HasType @x8 (FStar.OrdMap.ordmap @u1 @x3 @x4 @x6))
          (HasType @x9 (Tm_refine_c7577c1ad1012faf3d6fc3205006a186 @u1 @u2 @x3 @x4 @x6 @x8 @x5)))
         (HasType
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)
           @x9)
          @x5))
        :pattern
         ((ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)
           @x9))
        :qid FStar.OrdMapProps_interpretation_Tm_arrow_04a3194902f21a56251ae1b6d675ec85.1))
      (IsTotFun @x0)
      ;; def=FStar.OrdMapProps.fst(20,11-26,33); use=FStar.OrdMapProps.fst(20,58-26,33)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.OrdMapProps_interpretation_Tm_arrow_04a3194902f21a56251ae1b6d675ec85.2))
      ;; def=FStar.OrdMapProps.fst(20,11-26,33); use=FStar.OrdMapProps.fst(20,58-26,33)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 Prims.eqtype) (HasType @x4 (Tm_type @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.OrdMapProps_interpretation_Tm_arrow_04a3194902f21a56251ae1b6d675ec85.3))
      ;; def=FStar.OrdMapProps.fst(20,11-26,33); use=FStar.OrdMapProps.fst(20,58-26,33)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x3 Prims.eqtype) (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.OrdMapProps_interpretation_Tm_arrow_04a3194902f21a56251ae1b6d675ec85.4))
      ;; def=FStar.OrdMapProps.fst(20,11-26,33); use=FStar.OrdMapProps.fst(20,58-26,33)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 Prims.eqtype)
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (FStar.OrdMap.cmp @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid FStar.OrdMapProps_interpretation_Tm_arrow_04a3194902f21a56251ae1b6d675ec85.5))
      ;; def=FStar.OrdMapProps.fst(20,11-26,33); use=FStar.OrdMapProps.fst(20,58-26,33)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x3 Prims.eqtype)
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (FStar.OrdMap.cmp @x3))
          (HasType @x7 (Tm_arrow_f141781187bed94f00a373bf489f6a4e @x3 @x4 @x5 @u1 @u2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7))
        :qid FStar.OrdMapProps_interpretation_Tm_arrow_04a3194902f21a56251ae1b6d675ec85.6))
      ;; def=FStar.OrdMapProps.fst(20,11-26,33); use=FStar.OrdMapProps.fst(20,58-26,33)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x3 Prims.eqtype)
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (FStar.OrdMap.cmp @x3))
          (HasType @x7 (Tm_arrow_f141781187bed94f00a373bf489f6a4e @x3 @x4 @x5 @u1 @u2))
          (HasType @x8 (FStar.OrdMap.ordmap @u1 @x3 @x4 @x6)))
         (IsTotFun
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8))
        :qid FStar.OrdMapProps_interpretation_Tm_arrow_04a3194902f21a56251ae1b6d675ec85.7))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_04a3194902f21a56251ae1b6d675ec85 @u1 @u2)))
    :qid FStar.OrdMapProps_interpretation_Tm_arrow_04a3194902f21a56251ae1b6d675ec85))
  :named FStar.OrdMapProps_interpretation_Tm_arrow_04a3194902f21a56251ae1b6d675ec85))
(declare-fun FStar.OrdMapProps.fold@tok (Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMapProps.fst(22,8-22,12); use=FStar.OrdMapProps.fst(22,8-22,12)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.OrdMapProps.fst(22,8-22,12); use=FStar.OrdMapProps.fst(22,8-22,12)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (FStar.OrdMapProps.fold@tok @u0 @u1) @x2) @x3) @x4)
           @x5)
          @x6)
         @x7)
        @x8)
       (FStar.OrdMapProps.fold @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (FStar.OrdMapProps.fold@tok @u0 @u1) @x2) @x3) @x4)
            @x5)
           @x6)
          @x7)
         @x8))
      :pattern ((FStar.OrdMapProps.fold @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
      :qid token_correspondence_FStar.OrdMapProps.fold.1))
    :pattern ((FStar.OrdMapProps.fold@tok @u0 @u1))
    :qid token_correspondence_FStar.OrdMapProps.fold))
  :named token_correspondence_FStar.OrdMapProps.fold))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMapProps.fst(22,8-22,12); use=FStar.OrdMapProps.fst(22,8-22,12)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.OrdMapProps.fold@tok @u0 @u1)
     (Tm_arrow_04a3194902f21a56251ae1b6d675ec85 @u0 @u1))
    :pattern ((FStar.OrdMapProps.fold@tok @u0 @u1))
    :qid function_token_typing_FStar.OrdMapProps.fold))
  :named function_token_typing_FStar.OrdMapProps.fold))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMapProps.fst(22,8-22,12); use=FStar.OrdMapProps.fst(22,8-22,12)
  (forall
    ((@u0 Universe)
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
      (HasType @x2 Prims.eqtype)
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (FStar.OrdMap.cmp @x2))
      (HasType @x6 (Tm_arrow_f141781187bed94f00a373bf489f6a4e @x2 @x3 @x4 @u0 @u1))
      (HasType @x7 (FStar.OrdMap.ordmap @u0 @x2 @x3 @x5))
      (HasType @x8 (Tm_refine_c7577c1ad1012faf3d6fc3205006a186 @u0 @u1 @x2 @x3 @x5 @x7 @x4)))
     (HasType (FStar.OrdMapProps.fold @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8) @x4))
    :pattern ((FStar.OrdMapProps.fold @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_FStar.OrdMapProps.fold))
  :named typing_FStar.OrdMapProps.fold))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post t).
;   (forall (x: t). {:pattern Prims.guard_free (k x)} k x) ==>
;   ~(FStar.OrdMap.size m = 0 = true) ==>
;   (forall (b: Prims.bool).
;       FStar.OrdMap.size m = 0 == b ==>
;       (forall (b: FStar.Pervasives.Native.option (k & v)).
;           FStar.OrdMap.choose m == b ==>
;           (~(Some? b) ==> Prims.l_False) /\
;           (forall (b: k) (b: v).
;               b == FStar.Pervasives.Native.Some (b, b) ==>
;               FStar.OrdMap.size (FStar.OrdMap.remove b m) << FStar.OrdMap.size m)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec fold’
(push) ;; push{0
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
       (HasType @x0 (Prims.pure_post uu___336 x_854d073439708d96a24731b8c5ad390e_4))
       ;; def=Prims.fst(368,29-368,90); use=FStar.OrdMapProps.fst(23,2-26,33)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.OrdMapProps.fst(23,2-26,33)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.OrdMapProps.fst(23,2-26,33)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1))
       ;; def=Prims.fst(355,19-355,21); use=FStar.OrdMapProps.fst(23,2-26,33)
       (not
        ;; def=FStar.OrdMapProps.fst(23,5-23,15); use=FStar.OrdMapProps.fst(23,5-23,15)
        (=
         (Prims.op_Equality
          Prims.int
          (FStar.OrdMap.size
           uu___337
           x_9cd1733a5204f989dbb2f01d5984df93_2
           x_d25a10fec8201d80077e8494cb305368_3
           x_db2cd789b023eeccbb0b327fc82c73ad_5
           x_99f2d376ec941fdcb59cb90831b05dcc_7)
          (BoxInt 0))
         (BoxBool true))))
      ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMapProps.fst(23,2-26,33)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Prims.bool)
          ;; def=FStar.OrdMapProps.fst(23,5-26,33); use=FStar.OrdMapProps.fst(23,5-26,33)
          (=
           (Prims.op_Equality
            Prims.int
            (FStar.OrdMap.size
             uu___337
             x_9cd1733a5204f989dbb2f01d5984df93_2
             x_d25a10fec8201d80077e8494cb305368_3
             x_db2cd789b023eeccbb0b327fc82c73ad_5
             x_99f2d376ec941fdcb59cb90831b05dcc_7)
            (BoxInt 0))
           @x1))
         ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMapProps.fst(23,2-26,33)
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType
              @x2
              (FStar.Pervasives.Native.option
               uu___337
               (FStar.Pervasives.Native.tuple2
                U_zero
                uu___337
                x_9cd1733a5204f989dbb2f01d5984df93_2
                x_d25a10fec8201d80077e8494cb305368_3)))
             ;; def=FStar.OrdMapProps.fst(25,8-25,30); use=FStar.OrdMapProps.fst(25,8-25,30)
             (=
              (FStar.OrdMap.choose
               uu___337
               x_9cd1733a5204f989dbb2f01d5984df93_2
               x_d25a10fec8201d80077e8494cb305368_3
               x_db2cd789b023eeccbb0b327fc82c73ad_5
               x_99f2d376ec941fdcb59cb90831b05dcc_7)
              @x2))
            ;; def=Prims.fst(427,77-427,89); use=FStar.OrdMapProps.fst(23,2-26,33)
            (and
             (implies
              ;; def=FStar.OrdMapProps.fst(25,8-25,19); use=FStar.OrdMapProps.fst(25,8-25,19)
              (not
               ;; def=FStar.OrdMapProps.fst(25,8-25,19); use=FStar.OrdMapProps.fst(25,8-25,19)
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_Some
                 uu___337
                 (FStar.Pervasives.Native.tuple2
                  U_zero
                  uu___337
                  x_9cd1733a5204f989dbb2f01d5984df93_2
                  x_d25a10fec8201d80077e8494cb305368_3)
                 @x2)))
              label_1)
             ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMapProps.fst(23,2-26,33)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 x_9cd1733a5204f989dbb2f01d5984df93_2)
                ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMapProps.fst(23,2-26,33)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 x_d25a10fec8201d80077e8494cb305368_3)
                    ;; def=FStar.OrdMapProps.fst(25,8-25,19); use=FStar.OrdMapProps.fst(25,8-25,19)
                    (=
                     @x2
                     (FStar.Pervasives.Native.Some
                      uu___337
                      (FStar.Pervasives.Native.tuple2
                       U_zero
                       uu___337
                       x_9cd1733a5204f989dbb2f01d5984df93_2
                       x_d25a10fec8201d80077e8494cb305368_3)
                      (FStar.Pervasives.Native.Mktuple2
                       U_zero
                       uu___337
                       x_9cd1733a5204f989dbb2f01d5984df93_2
                       x_d25a10fec8201d80077e8494cb305368_3
                       @x3
                       @x4))))
                   ;; def=FStar.OrdMapProps.fst(23,2-26,33); use=FStar.OrdMapProps.fst(26,24-26,33)
                   (or
                    label_2
                    ;; def=FStar.OrdMapProps.fst(23,2-26,33); use=FStar.OrdMapProps.fst(26,24-26,33)
                    (Valid
                     ;; def=FStar.OrdMapProps.fst(23,2-26,33); use=FStar.OrdMapProps.fst(26,24-26,33)
                     (Prims.precedes
                      U_zero
                      U_zero
                      Prims.nat
                      Prims.nat
                      (FStar.OrdMap.size
                       uu___337
                       x_9cd1733a5204f989dbb2f01d5984df93_2
                       x_d25a10fec8201d80077e8494cb305368_3
                       x_db2cd789b023eeccbb0b327fc82c73ad_5
                       (FStar.OrdMap.remove
                        uu___337
                        x_9cd1733a5204f989dbb2f01d5984df93_2
                        x_d25a10fec8201d80077e8494cb305368_3
                        x_db2cd789b023eeccbb0b327fc82c73ad_5
                        @x3
                        x_99f2d376ec941fdcb59cb90831b05dcc_7))
                      (FStar.OrdMap.size
                       uu___337
                       x_9cd1733a5204f989dbb2f01d5984df93_2
                       x_d25a10fec8201d80077e8494cb305368_3
                       x_db2cd789b023eeccbb0b327fc82c73ad_5
                       x_99f2d376ec941fdcb59cb90831b05dcc_7)))))
                  :qid @query.5)))
               :qid @query.4))))
           :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.OrdMapProps.fold, 1)
; STATUS: unsat
