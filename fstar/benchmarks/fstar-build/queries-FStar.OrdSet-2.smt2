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

(declare-fun FStar.List.Tot.Base.mem (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.mem.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.OrdSet.cmp (Term) Term)
(declare-fun FStar.OrdSet.empty (Term Term) Term)
(declare-fun FStar.OrdSet.mem (Term Term Term Term) Term)
(declare-fun FStar.OrdSet.ordset (Term Term) Term)
(declare-fun FStar.OrdSet.sorted (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.OrdSet.sorted.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.OrdSet.tail (Term Term Term) Term)
(declare-fun FStar.OrdSet.total_order (Term Term) Term)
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
(declare-fun Prims.__proj__Cons__item__tl (Universe Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.l_or (Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
(declare-fun Prims.op_disEquality (Term Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
(declare-fun Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5 (Term Term Term Term) Term)
(declare-fun Tm_abs_41df18bdc27f65559c03246730a77806 (Term Term Term) Term)
(declare-fun Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9 (Term Term Term) Term)
(declare-fun Tm_abs_5095a085bf07aa102711fdc794a10d40 (Term Term) Term)
(declare-fun Tm_abs_86c2232049ba98db42e8f6d360efe23f (Term Term) Term)
(declare-fun Tm_abs_899358da1b845bf0f36f70489dce0c1b (Term Term Term) Term)
(declare-fun Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857 (Term Term) Term)
; a2: a -> Prims.GTot prop
(declare-fun Tm_arrow_81e65de2755319ee661cc1adc7d951e3 (Term) Term)
; _: a -> _: a -> bool
(declare-fun Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e (Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_396f98c83cb1d3d9b33fff075268c0f7 (Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 (Term Term) Term)
(declare-fun Tm_refine_ab7002f28034b3367f374997a0b53d50 (Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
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
;;; Fact-ids: Name FStar.List.Tot.Base.mem; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.mem @x0 @x1 @x2)
     (FStar.List.Tot.Base.mem.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.List.Tot.Base.mem @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.List.Tot.Base.mem.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.mem.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.OrdSet.sorted; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(25,8-25,14); use=FStar.OrdSet.fsti(25,8-25,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.OrdSet.sorted @x0 @x1 @x2)
     (FStar.OrdSet.sorted.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.OrdSet.sorted @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.OrdSet.sorted.fuel_instrumented))
  :named @fuel_correspondence_FStar.OrdSet.sorted.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.mem; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.List.Tot.Base.mem.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.mem.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.mem.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.OrdSet.sorted; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(25,8-25,14); use=FStar.OrdSet.fsti(25,8-25,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.OrdSet.sorted.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.OrdSet.sorted.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.OrdSet.sorted.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.OrdSet.sorted.fuel_instrumented))
  :named @fuel_irrelevance_FStar.OrdSet.sorted.fuel_instrumented))
; interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(18,18-18,19); use=FStar.OrdSet.fsti(18,33-19,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1))
     (and
      ;; def=FStar.OrdSet.fsti(18,18-18,19); use=FStar.OrdSet.fsti(18,33-19,16)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.OrdSet_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1)))
    :qid FStar.OrdSet_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named FStar.OrdSet_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
; interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(18,18-18,51); use=FStar.OrdSet.fsti(18,33-18,51)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x1))
     (and
      ;; def=FStar.OrdSet.fsti(18,18-18,51); use=FStar.OrdSet.fsti(18,33-18,51)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 @x1) (HasType @x3 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.OrdSet_interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e.1))
      (IsTotFun @x0)
      ;; def=FStar.OrdSet.fsti(18,18-18,51); use=FStar.OrdSet.fsti(18,33-18,51)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.OrdSet_interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x1)))
    :qid FStar.OrdSet_interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e))
  :named FStar.OrdSet_interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e))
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
; Equation for FStar.OrdSet.total_order
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(18,5-18,16); use=FStar.OrdSet.fsti(18,5-18,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.OrdSet.total_order @x0 @x1)
     (Prims.l_and
      (Prims.l_and
       (Prims.l_Forall U_zero @x0 (Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857 @x0 @x1))
       (Prims.l_Forall U_zero @x0 (Tm_abs_86c2232049ba98db42e8f6d360efe23f @x0 @x1)))
      (Prims.l_Forall U_zero @x0 (Tm_abs_5095a085bf07aa102711fdc794a10d40 @x0 @x1))))
    :pattern ((FStar.OrdSet.total_order @x0 @x1))
    :qid defn_equation_FStar.OrdSet.total_order))
  :named defn_equation_FStar.OrdSet.total_order))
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
; Equation for FStar.OrdSet.cmp
;;; Fact-ids: Name FStar.OrdSet.cmp; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(23,5-23,8); use=FStar.OrdSet.fsti(23,5-23,8)
  (forall ((@x0 Term))
   (! (= (FStar.OrdSet.cmp @x0) (Tm_refine_ab7002f28034b3367f374997a0b53d50 @x0))
    :pattern ((FStar.OrdSet.cmp @x0))
    :qid equation_FStar.OrdSet.cmp))
  :named equation_FStar.OrdSet.cmp))
; Equation for FStar.OrdSet.empty
;;; Fact-ids: Name FStar.OrdSet.empty; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(40,4-40,9); use=FStar.OrdSet.fst(40,4-40,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.OrdSet.empty @x0 @x1) (Prims.Nil U_zero @x0))
    :pattern ((FStar.OrdSet.empty @x0 @x1))
    :qid equation_FStar.OrdSet.empty))
  :named equation_FStar.OrdSet.empty))
; Equation for FStar.OrdSet.mem
;;; Fact-ids: Name FStar.OrdSet.mem; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(45,4-45,7); use=FStar.OrdSet.fst(45,4-45,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.OrdSet.mem @x0 @x1 @x2 @x3) (FStar.List.Tot.Base.mem @x0 @x2 @x3))
    :pattern ((FStar.OrdSet.mem @x0 @x1 @x2 @x3))
    :qid equation_FStar.OrdSet.mem))
  :named equation_FStar.OrdSet.mem))
; Equation for FStar.OrdSet.ordset
;;; Fact-ids: Name FStar.OrdSet.ordset; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(19,5-19,11); use=FStar.OrdSet.fst(19,5-19,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.OrdSet.ordset @x0 @x1) (Tm_refine_396f98c83cb1d3d9b33fff075268c0f7 @x0 @x1))
    :pattern ((FStar.OrdSet.ordset @x0 @x1))
    :qid equation_FStar.OrdSet.ordset))
  :named equation_FStar.OrdSet.ordset))
; Equation for FStar.OrdSet.tail
;;; Fact-ids: Name FStar.OrdSet.tail; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(42,4-42,8); use=FStar.OrdSet.fst(42,4-42,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.OrdSet.tail @x0 @x1 @x2) (Prims.__proj__Cons__item__tl U_zero @x0 @x2))
    :pattern ((FStar.OrdSet.tail @x0 @x1 @x2))
    :qid equation_FStar.OrdSet.tail))
  :named equation_FStar.OrdSet.tail))
; Equation for FStar.OrdSet.total_order
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(18,5-18,16); use=FStar.OrdSet.fsti(18,5-18,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Valid (FStar.OrdSet.total_order @x0 @x1))
     ;; def=FStar.OrdSet.fsti(19,3-21,38); use=FStar.OrdSet.fsti(19,3-21,38)
     (and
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
        :qid equation_FStar.OrdSet.total_order.1))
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
        :qid equation_FStar.OrdSet.total_order.2))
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
        :qid equation_FStar.OrdSet.total_order.3))))
    :pattern ((FStar.OrdSet.total_order @x0 @x1))
    :qid equation_FStar.OrdSet.total_order))
  :named equation_FStar.OrdSet.total_order))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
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
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.mem
;;; Fact-ids: Name FStar.List.Tot.Base.mem; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1) (HasType @x3 (Prims.list U_zero @x1)))
     (=
      (FStar.List.Tot.Base.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Prims.Nil @lb4)
        (BoxBool false)
        (ite
         (is-Prims.Cons @lb4)
         (let ((@lb5 (Prims.op_Equality @x1 (Prims.Cons_@hd @lb4) @x2)))
          (ite
           (= @lb5 (BoxBool true))
           (BoxBool true)
           (FStar.List.Tot.Base.mem.fuel_instrumented @u0 @x1 @x2 (Prims.Cons_@tl @lb4))))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.mem.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.List.Tot.Base.mem.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.mem.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.OrdSet.sorted
;;; Fact-ids: Name FStar.OrdSet.sorted; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(25,8-25,14); use=FStar.OrdSet.fsti(25,8-25,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (FStar.OrdSet.cmp @x1))
      (HasType @x3 (Prims.list U_zero @x1)))
     (=
      (FStar.OrdSet.sorted.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Prims.Nil @lb4)
        (BoxBool true)
        (ite
         (and (is-Prims.Cons @lb4) (is-Prims.Nil (Prims.Cons_@tl @lb4)))
         (BoxBool true)
         (ite
          (and (is-Prims.Cons @lb4) (is-Prims.Cons (Prims.Cons_@tl @lb4)))
          (Prims.op_AmpAmp
           (Prims.op_AmpAmp
            (ApplyTT (ApplyTT @x2 (Prims.Cons_@hd @lb4)) (Prims.Cons_@hd (Prims.Cons_@tl @lb4)))
            (Prims.op_disEquality @x1 (Prims.Cons_@hd @lb4) (Prims.Cons_@hd (Prims.Cons_@tl @lb4))))
           (FStar.OrdSet.sorted.fuel_instrumented
            @u0
            @x1
            @x2
            (Prims.Cons
             U_zero
             @x1
             (Prims.Cons_@hd (Prims.Cons_@tl @lb4))
             (Prims.Cons_@tl (Prims.Cons_@tl @lb4)))))
          Tm_unit))))))
    :weight 0
    :pattern ((FStar.OrdSet.sorted.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.OrdSet.sorted.fuel_instrumented))
  :named equation_with_fuel_FStar.OrdSet.sorted.fuel_instrumented))
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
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
; haseq for Tm_refine_396f98c83cb1d3d9b33fff075268c0f7
;;; Fact-ids: Name FStar.OrdSet.ordset; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(19,18-19,40); use=FStar.OrdSet.fst(19,18-19,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_396f98c83cb1d3d9b33fff075268c0f7 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_396f98c83cb1d3d9b33fff075268c0f7 @x0 @x1))))
    :qid haseqTm_refine_396f98c83cb1d3d9b33fff075268c0f7))
  :named haseqTm_refine_396f98c83cb1d3d9b33fff075268c0f7))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_9e27868bf8b51c15d65a2cfa9537b200
;;; Fact-ids: Name FStar.OrdSet.tail; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(39,32-39,56); use=FStar.OrdSet.fst(42,4-42,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1))))
    :qid haseqTm_refine_9e27868bf8b51c15d65a2cfa9537b200))
  :named haseqTm_refine_9e27868bf8b51c15d65a2cfa9537b200))
; haseq for Tm_refine_ab7002f28034b3367f374997a0b53d50
;;; Fact-ids: Name FStar.OrdSet.cmp; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(23,22-23,61); use=FStar.OrdSet.fsti(23,22-23,61)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ab7002f28034b3367f374997a0b53d50 @x0)))
     (Valid (Prims.hasEq U_zero (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ab7002f28034b3367f374997a0b53d50 @x0))))
    :qid haseqTm_refine_ab7002f28034b3367f374997a0b53d50))
  :named haseqTm_refine_ab7002f28034b3367f374997a0b53d50))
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
; kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(18,18-18,19); use=FStar.OrdSet.fsti(18,33-19,16)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
; kinding_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(18,18-18,51); use=FStar.OrdSet.fsti(18,33-18,51)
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
; Lemma: FStar.OrdSet.hasEq_ordset
;;; Fact-ids: Name FStar.OrdSet.hasEq_ordset; Namespace FStar.OrdSet
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
     ;; def=FStar.OrdSet.fsti(34,38-34,58); use=FStar.OrdSet.fst(21,4-21,16)
     (Valid
      ;; def=FStar.OrdSet.fsti(34,38-34,58); use=FStar.OrdSet.fst(21,4-21,16)
      (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern ((Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))
    :qid lemma_FStar.OrdSet.hasEq_ordset))
  :named lemma_FStar.OrdSet.hasEq_ordset))
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_disEquality @x0 @x1 @x2) (BoxBool (not (= @x1 @x2))))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid primitive_Prims.op_disEquality))
  :named primitive_Prims.op_disEquality))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.OrdSet.ordset; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(19,18-19,40); use=FStar.OrdSet.fst(19,18-19,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_396f98c83cb1d3d9b33fff075268c0f7 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(19,29-19,39)
      (BoxBool_proj_0 (FStar.OrdSet.sorted @x2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_396f98c83cb1d3d9b33fff075268c0f7 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_396f98c83cb1d3d9b33fff075268c0f7))
  :named refinement_interpretation_Tm_refine_396f98c83cb1d3d9b33fff075268c0f7))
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
;;; Fact-ids: Name FStar.OrdSet.tail; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(39,32-39,56); use=FStar.OrdSet.fst(42,4-42,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.OrdSet.ordset @x2 @x3))
      ;; def=FStar.OrdSet.fsti(39,46-39,54); use=FStar.OrdSet.fst(42,4-42,8)
      (not (= @x1 (FStar.OrdSet.empty @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_9e27868bf8b51c15d65a2cfa9537b200))
  :named refinement_interpretation_Tm_refine_9e27868bf8b51c15d65a2cfa9537b200))
; refinement_interpretation
;;; Fact-ids: Name FStar.OrdSet.cmp; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(23,22-23,61); use=FStar.OrdSet.fsti(23,22-23,61)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ab7002f28034b3367f374997a0b53d50 @x2))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x2))
      ;; def=FStar.OrdSet.fsti(23,45-23,60); use=FStar.OrdSet.fsti(23,45-23,60)
      (Valid
       ;; def=FStar.OrdSet.fsti(23,45-23,60); use=FStar.OrdSet.fsti(23,45-23,60)
       (FStar.OrdSet.total_order @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ab7002f28034b3367f374997a0b53d50 @x2)))
    :qid refinement_interpretation_Tm_refine_ab7002f28034b3367f374997a0b53d50))
  :named refinement_interpretation_Tm_refine_ab7002f28034b3367f374997a0b53d50))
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
; refinement kinding
;;; Fact-ids: Name FStar.OrdSet.ordset; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(19,18-19,40); use=FStar.OrdSet.fst(19,18-19,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_396f98c83cb1d3d9b33fff075268c0f7 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_396f98c83cb1d3d9b33fff075268c0f7 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_396f98c83cb1d3d9b33fff075268c0f7))
  :named refinement_kinding_Tm_refine_396f98c83cb1d3d9b33fff075268c0f7))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.OrdSet.tail; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(39,32-39,56); use=FStar.OrdSet.fst(42,4-42,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9e27868bf8b51c15d65a2cfa9537b200))
  :named refinement_kinding_Tm_refine_9e27868bf8b51c15d65a2cfa9537b200))
; refinement kinding
;;; Fact-ids: Name FStar.OrdSet.cmp; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(23,22-23,61); use=FStar.OrdSet.fsti(23,22-23,61)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_ab7002f28034b3367f374997a0b53d50 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ab7002f28034b3367f374997a0b53d50 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ab7002f28034b3367f374997a0b53d50))
  :named refinement_kinding_Tm_refine_ab7002f28034b3367f374997a0b53d50))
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
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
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
;;; Fact-ids: Name FStar.List.Tot.Base.mem; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1) (HasType @x3 (Prims.list U_zero @x1)))
     (HasType (FStar.List.Tot.Base.mem.fuel_instrumented @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.List.Tot.Base.mem.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.List.Tot.Base.mem.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.mem.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.OrdSet.sorted; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(25,8-25,14); use=FStar.OrdSet.fsti(25,8-25,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (FStar.OrdSet.cmp @x1))
      (HasType @x3 (Prims.list U_zero @x1)))
     (HasType (FStar.OrdSet.sorted.fuel_instrumented @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.OrdSet.sorted.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.OrdSet.sorted.fuel_instrumented))
  :named token_correspondence_FStar.OrdSet.sorted.fuel_instrumented))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.mem; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(240,8-240,11); use=FStar.List.Tot.Base.fst(240,8-240,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (Prims.list U_zero @x0)))
     (HasType (FStar.List.Tot.Base.mem @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.List.Tot.Base.mem @x0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.mem))
  :named typing_FStar.List.Tot.Base.mem))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.cmp; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(23,5-23,8); use=FStar.OrdSet.fsti(23,5-23,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.eqtype) (HasType (FStar.OrdSet.cmp @x0) (Tm_type U_zero)))
    :pattern ((FStar.OrdSet.cmp @x0))
    :qid typing_FStar.OrdSet.cmp))
  :named typing_FStar.OrdSet.cmp))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.empty; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(40,4-40,9); use=FStar.OrdSet.fst(40,4-40,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
     (HasType (FStar.OrdSet.empty @x0 @x1) (FStar.OrdSet.ordset @x0 @x1)))
    :pattern ((FStar.OrdSet.empty @x0 @x1))
    :qid typing_FStar.OrdSet.empty))
  :named typing_FStar.OrdSet.empty))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.mem; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(45,4-45,7); use=FStar.OrdSet.fst(45,4-45,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 @x0)
      (HasType @x3 (FStar.OrdSet.ordset @x0 @x1)))
     (HasType (FStar.OrdSet.mem @x0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.OrdSet.mem @x0 @x1 @x2 @x3))
    :qid typing_FStar.OrdSet.mem))
  :named typing_FStar.OrdSet.mem))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.ordset; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(19,5-19,11); use=FStar.OrdSet.fst(19,5-19,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
     (HasType (FStar.OrdSet.ordset @x0 @x1) (Tm_type U_zero)))
    :pattern ((FStar.OrdSet.ordset @x0 @x1))
    :qid typing_FStar.OrdSet.ordset))
  :named typing_FStar.OrdSet.ordset))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.sorted; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(25,8-25,14); use=FStar.OrdSet.fsti(25,8-25,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (Prims.list U_zero @x0)))
     (HasType (FStar.OrdSet.sorted @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.OrdSet.sorted @x0 @x1 @x2))
    :qid typing_FStar.OrdSet.sorted))
  :named typing_FStar.OrdSet.sorted))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.tail; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(42,4-42,8); use=FStar.OrdSet.fst(42,4-42,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1)))
     (HasType (FStar.OrdSet.tail @x0 @x1 @x2) (FStar.OrdSet.ordset @x0 @x1)))
    :pattern ((FStar.OrdSet.tail @x0 @x1 @x2))
    :qid typing_FStar.OrdSet.tail))
  :named typing_FStar.OrdSet.tail))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(18,5-18,16); use=FStar.OrdSet.fsti(18,5-18,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x0)))
     (HasType (FStar.OrdSet.total_order @x0 @x1) Prims.prop))
    :pattern ((FStar.OrdSet.total_order @x0 @x1))
    :qid typing_FStar.OrdSet.total_order))
  :named typing_FStar.OrdSet.total_order))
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
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; f : FStar.OrdSet.cmp a (FStar.OrdSet.cmp a)
(declare-fun x_8ef5587a6264fd81b0d3cac747e5a773_1 () Term)
; binder_x_8ef5587a6264fd81b0d3cac747e5a773_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_8ef5587a6264fd81b0d3cac747e5a773_1
   (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_8ef5587a6264fd81b0d3cac747e5a773_1))
; s : s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty} (s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty})
(declare-fun x_6d68efba385d9e1b939b5b0953db83c7_2 () Term)
(declare-fun Tm_refine_31eef98c6817ee5a89996faf2141219a () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_31eef98c6817ee5a89996faf2141219a (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_31eef98c6817ee5a89996faf2141219a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(50,26-50,53); use=FStar.OrdSet.fst(50,26-50,53)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_31eef98c6817ee5a89996faf2141219a)
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.OrdSet.ordset
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_8ef5587a6264fd81b0d3cac747e5a773_1))
      ;; def=FStar.OrdSet.fst(50,41-50,51); use=FStar.OrdSet.fst(50,41-50,51)
      (not
       (=
        @x1
        (FStar.OrdSet.empty
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_8ef5587a6264fd81b0d3cac747e5a773_1)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_31eef98c6817ee5a89996faf2141219a))
    :qid refinement_interpretation_Tm_refine_31eef98c6817ee5a89996faf2141219a))
  :named refinement_interpretation_Tm_refine_31eef98c6817ee5a89996faf2141219a))
; haseq for Tm_refine_31eef98c6817ee5a89996faf2141219a
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_31eef98c6817ee5a89996faf2141219a))
   (Valid
    (Prims.hasEq
     U_zero
     (FStar.OrdSet.ordset x_9cd1733a5204f989dbb2f01d5984df93_0 x_8ef5587a6264fd81b0d3cac747e5a773_1))))
  :named haseqTm_refine_31eef98c6817ee5a89996faf2141219a))
; binder_x_6d68efba385d9e1b939b5b0953db83c7_2
;;; Fact-ids: 
(assert
 (! (HasType x_6d68efba385d9e1b939b5b0953db83c7_2 Tm_refine_31eef98c6817ee5a89996faf2141219a)
  :named binder_x_6d68efba385d9e1b939b5b0953db83c7_2))
(declare-fun Tm_refine_3de3489ff39117903a3fcf04e323993d (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(50,21-54,35); use=FStar.OrdSet.fst(50,21-54,35)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_3de3489ff39117903a3fcf04e323993d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_3de3489ff39117903a3fcf04e323993d @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3de3489ff39117903a3fcf04e323993d))
  :named refinement_kinding_Tm_refine_3de3489ff39117903a3fcf04e323993d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(50,21-54,35); use=FStar.OrdSet.fst(50,21-54,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3de3489ff39117903a3fcf04e323993d @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.OrdSet.ordset @x2 @x3))
      ;; def=FStar.OrdSet.fst(50,41-50,51); use=FStar.OrdSet.fst(50,41-50,51)
      (not (= @x1 (FStar.OrdSet.empty @x2 @x3)))
      ;; def=FStar.OrdSet.fst(50,21-54,35); use=FStar.OrdSet.fst(50,21-54,35)
      ;; def=FStar.OrdSet.fst(50,21-54,35); use=FStar.OrdSet.fst(50,21-54,35)
      (or
       ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(52,4-54,35)
       (Valid
        ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(52,4-54,35)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         @x2
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.OrdSet.fst(50,21-54,35); use=FStar.OrdSet.fst(50,21-54,35)
       (and
        ;; def=FStar.OrdSet.fst(50,21-50,22); use=FStar.OrdSet.fst(50,21-50,22)
        (Valid
         ;; def=FStar.OrdSet.fst(50,21-50,22); use=FStar.OrdSet.fst(50,21-50,22)
         (Prims.op_Equals_Equals_Equals
          (U_succ U_zero)
          Prims.eqtype
          Prims.eqtype
          @x2
          x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.OrdSet.fst(50,24-54,35); use=FStar.OrdSet.fst(50,24-54,35)
        (or
         ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(52,4-54,35)
         (Valid
          ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(52,4-54,35)
          (Prims.precedes
           U_zero
           U_zero
           (FStar.OrdSet.cmp @x2)
           (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
           @x3
           x_8ef5587a6264fd81b0d3cac747e5a773_1))
         ;; def=FStar.OrdSet.fst(50,24-54,35); use=FStar.OrdSet.fst(50,24-54,35)
         (and
          ;; def=FStar.OrdSet.fst(50,24-50,25); use=FStar.OrdSet.fst(50,24-50,25)
          (Valid
           ;; def=FStar.OrdSet.fst(50,24-50,25); use=FStar.OrdSet.fst(50,24-50,25)
           (Prims.op_Equals_Equals_Equals
            U_zero
            (FStar.OrdSet.cmp @x2)
            (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
            @x3
            x_8ef5587a6264fd81b0d3cac747e5a773_1))
          ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(52,4-54,35)
          (Valid
           ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(52,4-54,35)
           (Prims.precedes
            U_zero
            U_zero
            (FStar.OrdSet.ordset @x2 @x3)
            (FStar.OrdSet.ordset
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_8ef5587a6264fd81b0d3cac747e5a773_1)
            @x1
            x_6d68efba385d9e1b939b5b0953db83c7_2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3de3489ff39117903a3fcf04e323993d @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_3de3489ff39117903a3fcf04e323993d))
  :named refinement_interpretation_Tm_refine_3de3489ff39117903a3fcf04e323993d))
; haseq for Tm_refine_3de3489ff39117903a3fcf04e323993d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(50,21-54,35); use=FStar.OrdSet.fst(50,21-54,35)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3de3489ff39117903a3fcf04e323993d @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_3de3489ff39117903a3fcf04e323993d @x0 @x1))))
    :qid haseqTm_refine_3de3489ff39117903a3fcf04e323993d))
  :named haseqTm_refine_3de3489ff39117903a3fcf04e323993d))
(declare-fun FStar.OrdSet.last_direct (Term Term Term) Term)

(declare-fun Tm_refine_00eeaf12d1610b63dba14127574fd9a7 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(51,28-51,42); use=FStar.OrdSet.fst(51,28-51,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_00eeaf12d1610b63dba14127574fd9a7 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_00eeaf12d1610b63dba14127574fd9a7 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_00eeaf12d1610b63dba14127574fd9a7))
  :named refinement_kinding_Tm_refine_00eeaf12d1610b63dba14127574fd9a7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(51,28-51,42); use=FStar.OrdSet.fst(51,28-51,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_00eeaf12d1610b63dba14127574fd9a7 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x2)
      ;; def=FStar.OrdSet.fst(51,33-51,40); use=FStar.OrdSet.fst(51,33-51,40)
      (BoxBool_proj_0 (FStar.OrdSet.mem @x2 @x3 @x1 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_00eeaf12d1610b63dba14127574fd9a7 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_00eeaf12d1610b63dba14127574fd9a7))
  :named refinement_interpretation_Tm_refine_00eeaf12d1610b63dba14127574fd9a7))
; haseq for Tm_refine_00eeaf12d1610b63dba14127574fd9a7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(51,28-51,42); use=FStar.OrdSet.fst(51,28-51,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_00eeaf12d1610b63dba14127574fd9a7 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero @x0)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_00eeaf12d1610b63dba14127574fd9a7 @x0 @x1 @x2))))
    :qid haseqTm_refine_00eeaf12d1610b63dba14127574fd9a7))
  :named haseqTm_refine_00eeaf12d1610b63dba14127574fd9a7))
(declare-fun Tm_refine_bcb8996492e8d0a8e27072ed034cce77 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(51,4-51,52); use=FStar.OrdSet.fst(51,4-51,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_bcb8996492e8d0a8e27072ed034cce77 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bcb8996492e8d0a8e27072ed034cce77 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bcb8996492e8d0a8e27072ed034cce77))
  :named refinement_kinding_Tm_refine_bcb8996492e8d0a8e27072ed034cce77))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(51,4-51,52); use=FStar.OrdSet.fst(51,4-51,52)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bcb8996492e8d0a8e27072ed034cce77 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x2)
      ;; def=FStar.OrdSet.fst(51,9-51,16); use=FStar.OrdSet.fst(51,9-51,16)
      (BoxBool_proj_0 (FStar.OrdSet.mem @x2 @x3 @x1 @x4))
      ;; def=FStar.OrdSet.fst(51,20-51,50); use=FStar.OrdSet.fst(51,20-51,50)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_00eeaf12d1610b63dba14127574fd9a7 @x2 @x3 @x4))
         ;; def=FStar.OrdSet.fst(51,44-51,49); use=FStar.OrdSet.fst(51,44-51,49)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x3 @x5) @x1)))
        :qid refinement_interpretation_Tm_refine_bcb8996492e8d0a8e27072ed034cce77.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bcb8996492e8d0a8e27072ed034cce77 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_bcb8996492e8d0a8e27072ed034cce77))
  :named refinement_interpretation_Tm_refine_bcb8996492e8d0a8e27072ed034cce77))
; haseq for Tm_refine_bcb8996492e8d0a8e27072ed034cce77
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(51,4-51,52); use=FStar.OrdSet.fst(51,4-51,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bcb8996492e8d0a8e27072ed034cce77 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero @x0)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bcb8996492e8d0a8e27072ed034cce77 @x0 @x1 @x2))))
    :qid haseqTm_refine_bcb8996492e8d0a8e27072ed034cce77))
  :named haseqTm_refine_bcb8996492e8d0a8e27072ed034cce77))
; s: (s: ordset a f {s <> empty}){a << a \/ a === a /\ (f << f \/ f === f /\ s << s)}   -> x: a{mem x s /\ (forall (z: a{mem z s}). f z x)}
(declare-fun Tm_arrow_bf95a995196948804bb742e421163376 () Term)
; kinding_Tm_arrow_bf95a995196948804bb742e421163376
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_bf95a995196948804bb742e421163376 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_bf95a995196948804bb742e421163376))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(50,21-54,35); use=FStar.OrdSet.fst(50,21-54,35)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_bf95a995196948804bb742e421163376)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_bf95a995196948804bb742e421163376))
    :qid FStar.OrdSet_pre_typing_Tm_arrow_bf95a995196948804bb742e421163376))
  :named FStar.OrdSet_pre_typing_Tm_arrow_bf95a995196948804bb742e421163376))
; interpretation_Tm_arrow_bf95a995196948804bb742e421163376
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(50,21-54,35); use=FStar.OrdSet.fst(50,21-54,35)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_bf95a995196948804bb742e421163376)
     (and
      ;; def=FStar.OrdSet.fst(50,21-54,35); use=FStar.OrdSet.fst(50,21-54,35)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (FStar.OrdSet.cmp @x1))
          (HasType @x3 (Tm_refine_3de3489ff39117903a3fcf04e323993d @x1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)
          (Tm_refine_bcb8996492e8d0a8e27072ed034cce77 @x1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.OrdSet_interpretation_Tm_arrow_bf95a995196948804bb742e421163376.1))
      (IsTotFun @x0)
      ;; def=FStar.OrdSet.fst(50,21-54,35); use=FStar.OrdSet.fst(50,21-54,35)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.OrdSet_interpretation_Tm_arrow_bf95a995196948804bb742e421163376.2))
      ;; def=FStar.OrdSet.fst(50,21-54,35); use=FStar.OrdSet.fst(50,21-54,35)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 (FStar.OrdSet.cmp @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.OrdSet_interpretation_Tm_arrow_bf95a995196948804bb742e421163376.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_bf95a995196948804bb742e421163376))
    :qid FStar.OrdSet_interpretation_Tm_arrow_bf95a995196948804bb742e421163376))
  :named FStar.OrdSet_interpretation_Tm_arrow_bf95a995196948804bb742e421163376))
(declare-fun FStar.OrdSet.last_direct@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(50,8-50,19); use=FStar.OrdSet.fst(50,8-50,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.OrdSet.last_direct@tok @x0) @x1) @x2)
     (FStar.OrdSet.last_direct @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT FStar.OrdSet.last_direct@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.OrdSet.last_direct))
  :named token_correspondence_FStar.OrdSet.last_direct))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(50,8-50,19); use=FStar.OrdSet.fst(50,8-50,19)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.OrdSet.last_direct@tok Tm_arrow_bf95a995196948804bb742e421163376))
     ;; def=FStar.OrdSet.fst(50,8-50,19); use=FStar.OrdSet.fst(50,8-50,19)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.OrdSet.last_direct@tok @x1) @x2) @x3)
        (FStar.OrdSet.last_direct @x1 @x2 @x3))
       :pattern ((FStar.OrdSet.last_direct @x1 @x2 @x3))
       :qid function_token_typing_FStar.OrdSet.last_direct.1)))
    :pattern ((ApplyTT @x0 FStar.OrdSet.last_direct@tok))
    :qid function_token_typing_FStar.OrdSet.last_direct))
  :named function_token_typing_FStar.OrdSet.last_direct))


; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(50,8-50,19); use=FStar.OrdSet.fst(50,8-50,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (Tm_refine_3de3489ff39117903a3fcf04e323993d @x0 @x1)))
     (HasType
      (FStar.OrdSet.last_direct @x0 @x1 @x2)
      (Tm_refine_bcb8996492e8d0a8e27072ed034cce77 @x0 @x1 @x2)))
    :pattern ((FStar.OrdSet.last_direct @x0 @x1 @x2))
    :qid typing_FStar.OrdSet.last_direct))
  :named typing_FStar.OrdSet.last_direct))
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b77fd6a9ace5662fb4ea7ef3872c9f31 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_b77fd6a9ace5662fb4ea7ef3872c9f31 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b77fd6a9ace5662fb4ea7ef3872c9f31))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(51,28-51,42); use=FStar.OrdSet.fst(52,4-54,35)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b77fd6a9ace5662fb4ea7ef3872c9f31)
     (and
      (HasTypeFuel @u0 @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
      ;; def=FStar.OrdSet.fst(51,33-51,40); use=FStar.OrdSet.fst(52,4-54,35)
      (BoxBool_proj_0
       (FStar.OrdSet.mem
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_8ef5587a6264fd81b0d3cac747e5a773_1
        @x1
        x_6d68efba385d9e1b939b5b0953db83c7_2))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_b77fd6a9ace5662fb4ea7ef3872c9f31))
    :qid refinement_interpretation_Tm_refine_b77fd6a9ace5662fb4ea7ef3872c9f31))
  :named refinement_interpretation_Tm_refine_b77fd6a9ace5662fb4ea7ef3872c9f31))
; haseq for Tm_refine_b77fd6a9ace5662fb4ea7ef3872c9f31
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_b77fd6a9ace5662fb4ea7ef3872c9f31))
   (Valid (Prims.hasEq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))
  :named haseqTm_refine_b77fd6a9ace5662fb4ea7ef3872c9f31))
(declare-fun Tm_refine_a4a963d19de135d9d52da348d6e5f0cb () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_a4a963d19de135d9d52da348d6e5f0cb (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_a4a963d19de135d9d52da348d6e5f0cb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(51,4-51,52); use=FStar.OrdSet.fst(52,4-54,35)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_a4a963d19de135d9d52da348d6e5f0cb)
     (and
      (HasTypeFuel @u0 @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
      ;; def=FStar.OrdSet.fst(51,9-51,16); use=FStar.OrdSet.fst(52,4-54,35)
      (BoxBool_proj_0
       (FStar.OrdSet.mem
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_8ef5587a6264fd81b0d3cac747e5a773_1
        @x1
        x_6d68efba385d9e1b939b5b0953db83c7_2))
      ;; def=FStar.OrdSet.fst(51,20-51,50); use=FStar.OrdSet.fst(52,4-54,35)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Tm_refine_b77fd6a9ace5662fb4ea7ef3872c9f31)
         ;; def=FStar.OrdSet.fst(51,44-51,49); use=FStar.OrdSet.fst(52,4-54,35)
         (BoxBool_proj_0 (ApplyTT (ApplyTT x_8ef5587a6264fd81b0d3cac747e5a773_1 @x2) @x1)))
        :qid refinement_interpretation_Tm_refine_a4a963d19de135d9d52da348d6e5f0cb.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_a4a963d19de135d9d52da348d6e5f0cb))
    :qid refinement_interpretation_Tm_refine_a4a963d19de135d9d52da348d6e5f0cb))
  :named refinement_interpretation_Tm_refine_a4a963d19de135d9d52da348d6e5f0cb))
; haseq for Tm_refine_a4a963d19de135d9d52da348d6e5f0cb
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_a4a963d19de135d9d52da348d6e5f0cb))
   (Valid (Prims.hasEq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))
  :named haseqTm_refine_a4a963d19de135d9d52da348d6e5f0cb))

(declare-fun Tm_refine_173c1a00d12814f17012e802dd6236f9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_173c1a00d12814f17012e802dd6236f9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_173c1a00d12814f17012e802dd6236f9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(50,21-54,35); use=FStar.OrdSet.fst(54,15-54,26)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_173c1a00d12814f17012e802dd6236f9)
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.OrdSet.ordset
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_8ef5587a6264fd81b0d3cac747e5a773_1))
      ;; def=FStar.OrdSet.fst(50,41-50,51); use=FStar.OrdSet.fst(54,15-54,26)
      (not
       (=
        @x1
        (FStar.OrdSet.empty
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_8ef5587a6264fd81b0d3cac747e5a773_1)))
      ;; def=FStar.OrdSet.fst(50,21-54,35); use=FStar.OrdSet.fst(54,15-54,26)
      ;; def=FStar.OrdSet.fst(50,21-54,35); use=FStar.OrdSet.fst(54,15-54,26)
      (or
       ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(54,15-54,26)
       (Valid
        ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(54,15-54,26)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(54,15-54,26)
       (Valid
        ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(54,15-54,26)
        (Prims.precedes
         U_zero
         U_zero
         (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
         (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
         x_8ef5587a6264fd81b0d3cac747e5a773_1
         x_8ef5587a6264fd81b0d3cac747e5a773_1))
       ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(54,15-54,26)
       (Valid
        ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(54,15-54,26)
        (Prims.precedes
         U_zero
         U_zero
         (FStar.OrdSet.ordset
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_8ef5587a6264fd81b0d3cac747e5a773_1)
         (FStar.OrdSet.ordset
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_8ef5587a6264fd81b0d3cac747e5a773_1)
         @x1
         x_6d68efba385d9e1b939b5b0953db83c7_2)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_173c1a00d12814f17012e802dd6236f9))
    :qid refinement_interpretation_Tm_refine_173c1a00d12814f17012e802dd6236f9))
  :named refinement_interpretation_Tm_refine_173c1a00d12814f17012e802dd6236f9))
; haseq for Tm_refine_173c1a00d12814f17012e802dd6236f9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_173c1a00d12814f17012e802dd6236f9))
   (Valid
    (Prims.hasEq
     U_zero
     (FStar.OrdSet.ordset x_9cd1733a5204f989dbb2f01d5984df93_0 x_8ef5587a6264fd81b0d3cac747e5a773_1))))
  :named haseqTm_refine_173c1a00d12814f17012e802dd6236f9))
(declare-fun Tm_refine_ed75788af61835893406ced72e33c72b () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_ed75788af61835893406ced72e33c72b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_ed75788af61835893406ced72e33c72b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(51,28-51,42); use=FStar.OrdSet.fst(52,4-54,35)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_ed75788af61835893406ced72e33c72b)
     (and
      (HasTypeFuel @u0 @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
      ;; def=FStar.OrdSet.fst(51,33-51,40); use=FStar.OrdSet.fst(52,4-54,35)
      (BoxBool_proj_0
       (FStar.OrdSet.mem
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_8ef5587a6264fd81b0d3cac747e5a773_1
        @x1
        (FStar.OrdSet.tail
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_8ef5587a6264fd81b0d3cac747e5a773_1
         x_6d68efba385d9e1b939b5b0953db83c7_2)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_ed75788af61835893406ced72e33c72b))
    :qid refinement_interpretation_Tm_refine_ed75788af61835893406ced72e33c72b))
  :named refinement_interpretation_Tm_refine_ed75788af61835893406ced72e33c72b))
; haseq for Tm_refine_ed75788af61835893406ced72e33c72b
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_ed75788af61835893406ced72e33c72b))
   (Valid (Prims.hasEq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))
  :named haseqTm_refine_ed75788af61835893406ced72e33c72b))
(declare-fun Tm_refine_4b802181224a425cd56ab53a030c982d () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4b802181224a425cd56ab53a030c982d (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4b802181224a425cd56ab53a030c982d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(51,4-51,52); use=FStar.OrdSet.fst(52,4-54,35)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4b802181224a425cd56ab53a030c982d)
     (and
      (HasTypeFuel @u0 @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
      ;; def=FStar.OrdSet.fst(51,9-51,16); use=FStar.OrdSet.fst(52,4-54,35)
      (BoxBool_proj_0
       (FStar.OrdSet.mem
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_8ef5587a6264fd81b0d3cac747e5a773_1
        @x1
        (FStar.OrdSet.tail
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_8ef5587a6264fd81b0d3cac747e5a773_1
         x_6d68efba385d9e1b939b5b0953db83c7_2)))
      ;; def=FStar.OrdSet.fst(51,20-51,50); use=FStar.OrdSet.fst(52,4-54,35)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Tm_refine_ed75788af61835893406ced72e33c72b)
         ;; def=FStar.OrdSet.fst(51,44-51,49); use=FStar.OrdSet.fst(52,4-54,35)
         (BoxBool_proj_0 (ApplyTT (ApplyTT x_8ef5587a6264fd81b0d3cac747e5a773_1 @x2) @x1)))
        :qid refinement_interpretation_Tm_refine_4b802181224a425cd56ab53a030c982d.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4b802181224a425cd56ab53a030c982d))
    :qid refinement_interpretation_Tm_refine_4b802181224a425cd56ab53a030c982d))
  :named refinement_interpretation_Tm_refine_4b802181224a425cd56ab53a030c982d))
; haseq for Tm_refine_4b802181224a425cd56ab53a030c982d
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4b802181224a425cd56ab53a030c982d))
   (Valid (Prims.hasEq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))
  :named haseqTm_refine_4b802181224a425cd56ab53a030c982d))




; Encoding query formula : forall (k:
;   Prims.pure_post (x: a{FStar.OrdSet.mem x s /\ (forall (z: a{FStar.OrdSet.mem z s}). f z x)})).
;   (forall (x: a{FStar.OrdSet.mem x s /\ (forall (z: a{FStar.OrdSet.mem z s}). f z x)}).
;       {:pattern Prims.guard_free (k x)}
;       k x) ==>
;   (~(Cons? s && Nil? s.tl) /\ ~(Cons? s && Cons? s.tl) ==> Prims.l_False) /\
;   (forall (b: a). s == [b] ==> FStar.OrdSet.mem b s /\ (forall (z: a{FStar.OrdSet.mem z s}). f z b)) /\
;   (~(Cons? s && Nil? s.tl) ==>
;     (forall (b: a) (b: a) (b: Prims.list a).
;         s == b :: b :: b ==>
;         FStar.OrdSet.tail s <> FStar.OrdSet.empty /\
;         (a << a \/ (f << f \/ FStar.OrdSet.tail s << s)) /\
;         (forall (return_val:
;             s: (s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty}){a << a \/ (f << f \/ s << s)})
;           .
;             return_val == FStar.OrdSet.tail s ==>
;             (forall (any_result:
;                 x:
;                 a
;                   { FStar.OrdSet.mem x (FStar.OrdSet.tail s) /\
;                     (forall (z: a{FStar.OrdSet.mem z (FStar.OrdSet.tail s)}). f z x) }).
;                 FStar.OrdSet.last_direct (FStar.OrdSet.tail s) == any_result ==>
;                 FStar.OrdSet.mem (FStar.OrdSet.last_direct (FStar.OrdSet.tail s))
;                   (FStar.OrdSet.tail s) /\
;                 (forall (z: a{FStar.OrdSet.mem z (FStar.OrdSet.tail s)}).
;                     f z (FStar.OrdSet.last_direct (FStar.OrdSet.tail s))) ==>
;                 FStar.OrdSet.mem (FStar.OrdSet.last_direct (FStar.OrdSet.tail s)) s /\
;                 (forall (z: a{FStar.OrdSet.mem z s}).
;                     f z (FStar.OrdSet.last_direct (FStar.OrdSet.tail s)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec last_direct’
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
       (HasType @x0 (Prims.pure_post U_zero Tm_refine_a4a963d19de135d9d52da348d6e5f0cb))
       ;; def=Prims.fst(368,29-368,90); use=FStar.OrdSet.fst(52,4-54,35)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(52,4-54,35)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(52,4-54,35)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(52,4-54,35)
      (and
       (implies
        ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(52,4-54,35)
        (and
         ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(52,4-54,35)
         (not
          ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(52,4-54,35)
          (and
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_6d68efba385d9e1b939b5b0953db83c7_2))
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             (Prims.__proj__Cons__item__tl
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_6d68efba385d9e1b939b5b0953db83c7_2)))))
         ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(52,4-54,35)
         (not
          ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(52,4-54,35)
          (and
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_6d68efba385d9e1b939b5b0953db83c7_2))
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             (Prims.__proj__Cons__item__tl
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_6d68efba385d9e1b939b5b0953db83c7_2))))))
        label_1)
       ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(52,4-54,35)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=FStar.OrdSet.fst(50,27-53,7); use=FStar.OrdSet.fst(52,10-53,7)
           (=
            x_6d68efba385d9e1b939b5b0953db83c7_2
            (Prims.Cons
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             @x1
             (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
          ;; def=FStar.OrdSet.fst(51,9-51,50); use=FStar.OrdSet.fst(53,11-53,12)
          (and
           ;; def=FStar.OrdSet.fst(51,9-51,16); use=FStar.OrdSet.fst(53,11-53,12)
           (or
            label_2
            ;; def=FStar.OrdSet.fst(51,9-51,16); use=FStar.OrdSet.fst(53,11-53,12)
            (BoxBool_proj_0
             (FStar.OrdSet.mem
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_8ef5587a6264fd81b0d3cac747e5a773_1
              @x1
              x_6d68efba385d9e1b939b5b0953db83c7_2)))
           ;; def=FStar.OrdSet.fst(51,20-51,50); use=FStar.OrdSet.fst(53,11-53,12)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Tm_refine_b77fd6a9ace5662fb4ea7ef3872c9f31)
              ;; def=FStar.OrdSet.fst(51,44-51,49); use=FStar.OrdSet.fst(53,11-53,12)
              (or
               label_3
               ;; def=FStar.OrdSet.fst(51,44-51,49); use=FStar.OrdSet.fst(53,11-53,12)
               (BoxBool_proj_0 (ApplyTT (ApplyTT x_8ef5587a6264fd81b0d3cac747e5a773_1 @x2) @x1))))
             :qid @query.3))))
         :qid @query.2))
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.OrdSet.fst(52,4-54,35)
        (not
         ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(52,4-54,35)
         (and
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_6d68efba385d9e1b939b5b0953db83c7_2))
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            (Prims.__proj__Cons__item__tl
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_6d68efba385d9e1b939b5b0953db83c7_2)))))
        ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(52,4-54,35)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(52,4-54,35)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
              ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(52,4-54,35)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                  ;; def=FStar.OrdSet.fst(50,27-54,11); use=FStar.OrdSet.fst(52,10-54,11)
                  (=
                   x_6d68efba385d9e1b939b5b0953db83c7_2
                   (Prims.Cons
                    U_zero
                    x_9cd1733a5204f989dbb2f01d5984df93_0
                    @x1
                    (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3))))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(52,4-54,35)
                 (and
                  ;; def=FStar.OrdSet.fst(50,41-50,51); use=FStar.OrdSet.fst(54,27-54,35)
                  (or
                   label_4
                   ;; def=FStar.OrdSet.fst(50,41-50,51); use=FStar.OrdSet.fst(54,27-54,35)
                   (not
                    (=
                     (FStar.OrdSet.tail
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_8ef5587a6264fd81b0d3cac747e5a773_1
                      x_6d68efba385d9e1b939b5b0953db83c7_2)
                     (FStar.OrdSet.empty
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_8ef5587a6264fd81b0d3cac747e5a773_1))))
                  ;; def=FStar.OrdSet.fst(50,21-54,35); use=FStar.OrdSet.fst(54,27-54,35)
                  (or
                   label_5
                   ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(54,27-54,35)
                   (Valid
                    ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(54,27-54,35)
                    (Prims.precedes
                     (U_succ U_zero)
                     (U_succ U_zero)
                     Prims.eqtype
                     Prims.eqtype
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_9cd1733a5204f989dbb2f01d5984df93_0))
                   ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(54,27-54,35)
                   (Valid
                    ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(54,27-54,35)
                    (Prims.precedes
                     U_zero
                     U_zero
                     (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
                     (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
                     x_8ef5587a6264fd81b0d3cac747e5a773_1
                     x_8ef5587a6264fd81b0d3cac747e5a773_1))
                   ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(54,27-54,35)
                   (Valid
                    ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(54,27-54,35)
                    (Prims.precedes
                     U_zero
                     U_zero
                     (FStar.OrdSet.ordset
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_8ef5587a6264fd81b0d3cac747e5a773_1)
                     (FStar.OrdSet.ordset
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_8ef5587a6264fd81b0d3cac747e5a773_1)
                     (FStar.OrdSet.tail
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_8ef5587a6264fd81b0d3cac747e5a773_1
                      x_6d68efba385d9e1b939b5b0953db83c7_2)
                     x_6d68efba385d9e1b939b5b0953db83c7_2)))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.OrdSet.fst(52,4-54,35)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 Tm_refine_173c1a00d12814f17012e802dd6236f9)
                      ;; def=Prims.fst(322,26-322,41); use=FStar.OrdSet.fst(52,4-54,35)
                      (=
                       @x4
                       (FStar.OrdSet.tail
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        x_8ef5587a6264fd81b0d3cac747e5a773_1
                        x_6d68efba385d9e1b939b5b0953db83c7_2)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(52,4-54,35)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 Tm_refine_4b802181224a425cd56ab53a030c982d)
                         ;; def=FStar.OrdSet.fst(51,4-54,35); use=FStar.OrdSet.fst(52,4-54,35)
                         (=
                          (FStar.OrdSet.last_direct
                           x_9cd1733a5204f989dbb2f01d5984df93_0
                           x_8ef5587a6264fd81b0d3cac747e5a773_1
                           (FStar.OrdSet.tail
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            x_8ef5587a6264fd81b0d3cac747e5a773_1
                            x_6d68efba385d9e1b939b5b0953db83c7_2))
                          @x5)
                         ;; def=FStar.OrdSet.fst(51,9-51,16); use=FStar.OrdSet.fst(54,15-54,35)
                         (BoxBool_proj_0
                          (FStar.OrdSet.mem
                           x_9cd1733a5204f989dbb2f01d5984df93_0
                           x_8ef5587a6264fd81b0d3cac747e5a773_1
                           (FStar.OrdSet.last_direct
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            x_8ef5587a6264fd81b0d3cac747e5a773_1
                            (FStar.OrdSet.tail
                             x_9cd1733a5204f989dbb2f01d5984df93_0
                             x_8ef5587a6264fd81b0d3cac747e5a773_1
                             x_6d68efba385d9e1b939b5b0953db83c7_2))
                           (FStar.OrdSet.tail
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            x_8ef5587a6264fd81b0d3cac747e5a773_1
                            x_6d68efba385d9e1b939b5b0953db83c7_2)))
                         ;; def=FStar.OrdSet.fst(51,20-51,50); use=FStar.OrdSet.fst(54,15-54,35)
                         (forall ((@x6 Term))
                          (! (implies
                            (HasType @x6 Tm_refine_ed75788af61835893406ced72e33c72b)
                            ;; def=FStar.OrdSet.fst(51,44-51,49); use=FStar.OrdSet.fst(54,15-54,35)
                            (BoxBool_proj_0
                             (ApplyTT
                              (ApplyTT x_8ef5587a6264fd81b0d3cac747e5a773_1 @x6)
                              (FStar.OrdSet.last_direct
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               x_8ef5587a6264fd81b0d3cac747e5a773_1
                               (FStar.OrdSet.tail
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                x_8ef5587a6264fd81b0d3cac747e5a773_1
                                x_6d68efba385d9e1b939b5b0953db83c7_2)))))
                           :qid @query.9)))
                        ;; def=FStar.OrdSet.fst(51,9-51,50); use=FStar.OrdSet.fst(54,15-54,35)
                        (and
                         ;; def=FStar.OrdSet.fst(51,9-51,16); use=FStar.OrdSet.fst(54,15-54,35)
                         (or
                          label_6
                          ;; def=FStar.OrdSet.fst(51,9-51,16); use=FStar.OrdSet.fst(54,15-54,35)
                          (BoxBool_proj_0
                           (FStar.OrdSet.mem
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            x_8ef5587a6264fd81b0d3cac747e5a773_1
                            (FStar.OrdSet.last_direct
                             x_9cd1733a5204f989dbb2f01d5984df93_0
                             x_8ef5587a6264fd81b0d3cac747e5a773_1
                             (FStar.OrdSet.tail
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              x_8ef5587a6264fd81b0d3cac747e5a773_1
                              x_6d68efba385d9e1b939b5b0953db83c7_2))
                            x_6d68efba385d9e1b939b5b0953db83c7_2)))
                         ;; def=FStar.OrdSet.fst(51,20-51,50); use=FStar.OrdSet.fst(54,15-54,35)
                         (forall ((@x6 Term))
                          (! (implies
                            (HasType @x6 Tm_refine_b77fd6a9ace5662fb4ea7ef3872c9f31)
                            ;; def=FStar.OrdSet.fst(51,44-51,49); use=FStar.OrdSet.fst(54,15-54,35)
                            (or
                             label_7
                             ;; def=FStar.OrdSet.fst(51,44-51,49); use=FStar.OrdSet.fst(54,15-54,35)
                             (BoxBool_proj_0
                              (ApplyTT
                               (ApplyTT x_8ef5587a6264fd81b0d3cac747e5a773_1 @x6)
                               (FStar.OrdSet.last_direct
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                x_8ef5587a6264fd81b0d3cac747e5a773_1
                                (FStar.OrdSet.tail
                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                 x_8ef5587a6264fd81b0d3cac747e5a773_1
                                 x_6d68efba385d9e1b939b5b0953db83c7_2))))))
                           :qid @query.10))))
                       :qid @query.8)))
                    :qid @query.7))))
                :qid @query.6)))
             :qid @query.5)))
          :qid @query.4)))))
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

; QUERY ID: (FStar.OrdSet.last_direct, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : (forall (a: Prims.eqtype) (f: FStar.OrdSet.cmp a).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     forall (s: FStar.OrdSet.ordset a f).
;       (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;       Prims.hasEq (FStar.OrdSet.ordset a f)) /\
; (forall (a: Prims.eqtype)
;     (f: FStar.OrdSet.cmp a)
;     (s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty})
;     (a: Prims.eqtype)
;     (f: FStar.OrdSet.cmp a).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     forall (s: FStar.OrdSet.ordset a f).
;       (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;       Prims.hasEq (FStar.OrdSet.ordset a f))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec last_direct’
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
   ;; def=FStar.OrdSet.fst(50,0-54,35); use=FStar.OrdSet.fst(50,0-54,35)
   (and
    ;; def=FStar.OrdSet.fst(50,0-54,35); use=FStar.OrdSet.fst(50,0-54,35)
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
       ;; def=FStar.OrdSet.fst(52,4-54,35); use=FStar.OrdSet.fst(52,4-54,35)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(50,41-50,42)
          (or
           label_1
           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(52,4-54,35)
           (Valid
            ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(52,4-54,35)
            (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
         :qid @query.1)))
      :qid @query))
    ;; def=FStar.OrdSet.fst(50,0-54,35); use=FStar.OrdSet.fst(50,0-54,35)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (implies
       (and
        (HasType @x0 Prims.eqtype)
        (HasType @x1 (FStar.OrdSet.cmp @x0))
        (HasType @x2 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1))
        (HasType @x3 Prims.eqtype)
        (HasType @x4 (FStar.OrdSet.cmp @x3)))
       ;; def=FStar.OrdSet.fst(50,21-54,35); use=FStar.OrdSet.fst(50,21-54,35)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 (FStar.OrdSet.ordset @x3 @x4))
          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(50,41-50,42)
          (or
           label_2
           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(50,41-50,42)
           (Valid
            ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(50,41-50,42)
            (Prims.hasEq U_zero (FStar.OrdSet.ordset @x3 @x4)))))
         :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.OrdSet.last_direct, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.length (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.length.fuel_instrumented (Fuel Universe Term Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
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
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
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
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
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
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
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

; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.OrdSet.cmp a)
;   (s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty}).
;   (* - Could not prove post-condition *)
;   FStar.OrdSet.sorted f s /\ s <> FStar.OrdSet.empty ==> FStar.List.Tot.Base.length s > 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘let last_lib’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.OrdSet.cmp @x0))
       (HasType @x2 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1))
       ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(57,30-57,31)
       (BoxBool_proj_0 (FStar.OrdSet.sorted @x0 @x1 @x2))
       ;; def=FStar.OrdSet.fst(56,34-56,44); use=FStar.OrdSet.fst(57,30-57,31)
       (not (= @x2 (FStar.OrdSet.empty @x0 @x1))))
      ;; def=FStar.List.Tot.Base.fst(482,32-482,44); use=FStar.OrdSet.fst(57,30-57,31)
      (or
       label_1
       ;; def=FStar.List.Tot.Base.fst(482,32-482,44); use=FStar.OrdSet.fst(57,30-57,31)
       (> (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x0 @x2)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.OrdSet.last_lib, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype) (f: FStar.OrdSet.cmp a).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (s: FStar.OrdSet.ordset a f).
;     (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;     Prims.hasEq (FStar.OrdSet.ordset a f)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let last_lib’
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
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
      ;; def=FStar.OrdSet.fst(57,4-57,32); use=FStar.OrdSet.fst(57,4-57,32)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
         ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(56,34-56,35)
         (or
          label_1
          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(57,4-57,32)
          (Valid
           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(57,4-57,32)
           (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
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

; QUERY ID: (FStar.OrdSet.last_lib, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.hd (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.splitAt (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.splitAt.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.unsnoc (Universe Term Term) Term)
(declare-fun FStar.OrdSet.last_direct (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.OrdSet.last_direct.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.OrdSet.last_lib (Term Term Term) Term)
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
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Pervasives.Native.snd (Universe Universe Term Term Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Tm_refine_00eeaf12d1610b63dba14127574fd9a7 (Term Term Term) Term)
(declare-fun Tm_refine_ad19d4e5d45babbd9c988fd76538d83c (Universe Term) Term)
(declare-fun Tm_refine_bcb8996492e8d0a8e27072ed034cce77 (Term Term Term) Term)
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
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.splitAt; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(464,8-464,15); use=FStar.List.Tot.Base.fst(464,8-464,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.splitAt @u0 @x1 @x2 @x3)
     (FStar.List.Tot.Base.splitAt.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.splitAt @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.List.Tot.Base.splitAt.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.splitAt.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.OrdSet.last_direct; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(50,8-50,19); use=FStar.OrdSet.fst(50,8-50,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.OrdSet.last_direct @x0 @x1 @x2)
     (FStar.OrdSet.last_direct.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.OrdSet.last_direct @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.OrdSet.last_direct.fuel_instrumented))
  :named @fuel_correspondence_FStar.OrdSet.last_direct.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.splitAt; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(464,8-464,15); use=FStar.List.Tot.Base.fst(464,8-464,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.splitAt.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.List.Tot.Base.splitAt.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.List.Tot.Base.splitAt.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.splitAt.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.splitAt.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.OrdSet.last_direct; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(50,8-50,19); use=FStar.OrdSet.fst(50,8-50,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.OrdSet.last_direct.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.OrdSet.last_direct.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.OrdSet.last_direct.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.OrdSet.last_direct.fuel_instrumented))
  :named @fuel_irrelevance_FStar.OrdSet.last_direct.fuel_instrumented))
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
; Equation for FStar.List.Tot.Base.hd
;;; Fact-ids: Name FStar.List.Tot.Base.hd; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(39,4-39,6); use=FStar.List.Tot.Base.fst(39,4-39,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.hd @u0 @x1 @x2)
     (let ((@lb3 @x2)) (ite (is-Prims.Cons @lb3) (Prims.Cons_@hd @lb3) Tm_unit)))
    :pattern ((FStar.List.Tot.Base.hd @u0 @x1 @x2))
    :qid equation_FStar.List.Tot.Base.hd))
  :named equation_FStar.List.Tot.Base.hd))
; Equation for FStar.List.Tot.Base.unsnoc
;;; Fact-ids: Name FStar.List.Tot.Base.unsnoc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(483,4-483,10); use=FStar.List.Tot.Base.fst(483,4-483,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.unsnoc @u0 @x1 @x2)
     (let
       ((@lb3
         (FStar.List.Tot.Base.splitAt
          @u0
          @x1
          (Prims.op_Subtraction (FStar.List.Tot.Base.length @u0 @x1 @x2) (BoxInt 1))
          @x2)))
      (FStar.Pervasives.Native.Mktuple2
       @u0
       @u0
       (Prims.list @u0 @x1)
       @x1
       (FStar.Pervasives.Native.Mktuple2_@_1 @lb3)
       (FStar.List.Tot.Base.hd @u0 @x1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb3)))))
    :pattern ((FStar.List.Tot.Base.unsnoc @u0 @x1 @x2))
    :qid equation_FStar.List.Tot.Base.unsnoc))
  :named equation_FStar.List.Tot.Base.unsnoc))
; Equation for FStar.OrdSet.last_lib
;;; Fact-ids: Name FStar.OrdSet.last_lib; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(56,4-56,12); use=FStar.OrdSet.fst(56,4-56,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.OrdSet.last_lib @x0 @x1 @x2)
     (FStar.Pervasives.Native.snd
      U_zero
      U_zero
      (Prims.list U_zero @x0)
      @x0
      (FStar.List.Tot.Base.unsnoc U_zero @x0 @x2)))
    :pattern ((FStar.OrdSet.last_lib @x0 @x1 @x2))
    :qid equation_FStar.OrdSet.last_lib))
  :named equation_FStar.OrdSet.last_lib))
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
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.splitAt
;;; Fact-ids: Name FStar.List.Tot.Base.splitAt; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(464,8-464,15); use=FStar.List.Tot.Base.fst(464,8-464,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 Prims.nat) (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.splitAt.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 (Prims.op_Equality Prims.int @x3 (BoxInt 0))))
       (ite
        (= @lb5 (BoxBool true))
        (FStar.Pervasives.Native.Mktuple2
         @u1
         @u1
         (Prims.list @u1 @x2)
         (Prims.list @u1 @x2)
         (Prims.Nil @u1 @x2)
         @x4)
        (let ((@lb6 @x4))
         (ite
          (is-Prims.Nil @lb6)
          (FStar.Pervasives.Native.Mktuple2
           @u1
           @u1
           (Prims.list @u1 @x2)
           (Prims.list @u1 @x2)
           (Prims.Nil @u1 @x2)
           @x4)
          (ite
           (is-Prims.Cons @lb6)
           (let
             ((@lb7
               (FStar.List.Tot.Base.splitAt.fuel_instrumented
                @u0
                @u1
                @x2
                (Prims.op_Subtraction @x3 (BoxInt 1))
                (Prims.Cons_@tl @lb6))))
            (FStar.Pervasives.Native.Mktuple2
             @u1
             @u1
             (Prims.list @u1 @x2)
             (Prims.list @u1 @x2)
             (Prims.Cons @u1 @x2 (Prims.Cons_@hd @lb6) (FStar.Pervasives.Native.Mktuple2_@_1 @lb7))
             (FStar.Pervasives.Native.Mktuple2_@_2 @lb7)))
           Tm_unit)))))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.splitAt.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.List.Tot.Base.splitAt.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.splitAt.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.OrdSet.last_direct
;;; Fact-ids: Name FStar.OrdSet.last_direct; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(50,8-50,19); use=FStar.OrdSet.fst(50,8-50,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (FStar.OrdSet.cmp @x1))
      (HasType @x3 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x1 @x2)))
     (=
      (FStar.OrdSet.last_direct.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (and (is-Prims.Cons @lb4) (is-Prims.Nil (Prims.Cons_@tl @lb4)))
        (Prims.Cons_@hd @lb4)
        (ite
         (and (is-Prims.Cons @lb4) (is-Prims.Cons (Prims.Cons_@tl @lb4)))
         (FStar.OrdSet.last_direct.fuel_instrumented @u0 @x1 @x2 (FStar.OrdSet.tail @x1 @x2 @x3))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.OrdSet.last_direct.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.OrdSet.last_direct.fuel_instrumented))
  :named equation_with_fuel_FStar.OrdSet.last_direct.fuel_instrumented))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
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
; haseq for Tm_refine_00eeaf12d1610b63dba14127574fd9a7
;;; Fact-ids: Name FStar.OrdSet.last_direct; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(51,28-51,42); use=FStar.OrdSet.fst(51,28-51,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_00eeaf12d1610b63dba14127574fd9a7 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero @x0)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_00eeaf12d1610b63dba14127574fd9a7 @x0 @x1 @x2))))
    :qid haseqTm_refine_00eeaf12d1610b63dba14127574fd9a7))
  :named haseqTm_refine_00eeaf12d1610b63dba14127574fd9a7))
; haseq for Tm_refine_ad19d4e5d45babbd9c988fd76538d83c
;;; Fact-ids: Name FStar.List.Tot.Base.unsnoc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(482,23-482,45); use=FStar.List.Tot.Base.fst(483,4-483,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_ad19d4e5d45babbd9c988fd76538d83c @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_ad19d4e5d45babbd9c988fd76538d83c @u0 @x1))))
    :qid haseqTm_refine_ad19d4e5d45babbd9c988fd76538d83c))
  :named haseqTm_refine_ad19d4e5d45babbd9c988fd76538d83c))
; haseq for Tm_refine_bcb8996492e8d0a8e27072ed034cce77
;;; Fact-ids: Name FStar.OrdSet.last_direct; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(51,4-51,52); use=FStar.OrdSet.fst(51,4-51,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bcb8996492e8d0a8e27072ed034cce77 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero @x0)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bcb8996492e8d0a8e27072ed034cce77 @x0 @x1 @x2))))
    :qid haseqTm_refine_bcb8996492e8d0a8e27072ed034cce77))
  :named haseqTm_refine_bcb8996492e8d0a8e27072ed034cce77))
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
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.OrdSet.last_direct; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(51,28-51,42); use=FStar.OrdSet.fst(51,28-51,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_00eeaf12d1610b63dba14127574fd9a7 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x2)
      ;; def=FStar.OrdSet.fst(51,33-51,40); use=FStar.OrdSet.fst(51,33-51,40)
      (BoxBool_proj_0 (FStar.OrdSet.mem @x2 @x3 @x1 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_00eeaf12d1610b63dba14127574fd9a7 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_00eeaf12d1610b63dba14127574fd9a7))
  :named refinement_interpretation_Tm_refine_00eeaf12d1610b63dba14127574fd9a7))
; refinement_interpretation
;;; Fact-ids: Name FStar.List.Tot.Base.unsnoc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(482,23-482,45); use=FStar.List.Tot.Base.fst(483,4-483,10)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ad19d4e5d45babbd9c988fd76538d83c @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.List.Tot.Base.fst(482,32-482,44); use=FStar.List.Tot.Base.fst(483,4-483,10)
      (> (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x3 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ad19d4e5d45babbd9c988fd76538d83c @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_ad19d4e5d45babbd9c988fd76538d83c))
  :named refinement_interpretation_Tm_refine_ad19d4e5d45babbd9c988fd76538d83c))
; refinement_interpretation
;;; Fact-ids: Name FStar.OrdSet.last_direct; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(51,4-51,52); use=FStar.OrdSet.fst(51,4-51,52)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bcb8996492e8d0a8e27072ed034cce77 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x2)
      ;; def=FStar.OrdSet.fst(51,9-51,16); use=FStar.OrdSet.fst(51,9-51,16)
      (BoxBool_proj_0 (FStar.OrdSet.mem @x2 @x3 @x1 @x4))
      ;; def=FStar.OrdSet.fst(51,20-51,50); use=FStar.OrdSet.fst(51,20-51,50)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_00eeaf12d1610b63dba14127574fd9a7 @x2 @x3 @x4))
         ;; def=FStar.OrdSet.fst(51,44-51,49); use=FStar.OrdSet.fst(51,44-51,49)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x3 @x5) @x1)))
        :qid refinement_interpretation_Tm_refine_bcb8996492e8d0a8e27072ed034cce77.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bcb8996492e8d0a8e27072ed034cce77 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_bcb8996492e8d0a8e27072ed034cce77))
  :named refinement_interpretation_Tm_refine_bcb8996492e8d0a8e27072ed034cce77))
; refinement kinding
;;; Fact-ids: Name FStar.OrdSet.last_direct; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(51,28-51,42); use=FStar.OrdSet.fst(51,28-51,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_00eeaf12d1610b63dba14127574fd9a7 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_00eeaf12d1610b63dba14127574fd9a7 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_00eeaf12d1610b63dba14127574fd9a7))
  :named refinement_kinding_Tm_refine_00eeaf12d1610b63dba14127574fd9a7))
; refinement kinding
;;; Fact-ids: Name FStar.List.Tot.Base.unsnoc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(482,23-482,45); use=FStar.List.Tot.Base.fst(483,4-483,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_ad19d4e5d45babbd9c988fd76538d83c @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_ad19d4e5d45babbd9c988fd76538d83c @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_ad19d4e5d45babbd9c988fd76538d83c))
  :named refinement_kinding_Tm_refine_ad19d4e5d45babbd9c988fd76538d83c))
; refinement kinding
;;; Fact-ids: Name FStar.OrdSet.last_direct; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(51,4-51,52); use=FStar.OrdSet.fst(51,4-51,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_bcb8996492e8d0a8e27072ed034cce77 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bcb8996492e8d0a8e27072ed034cce77 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bcb8996492e8d0a8e27072ed034cce77))
  :named refinement_kinding_Tm_refine_bcb8996492e8d0a8e27072ed034cce77))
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
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.splitAt; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(464,8-464,15); use=FStar.List.Tot.Base.fst(464,8-464,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 Prims.nat) (HasType @x4 (Prims.list @u1 @x2)))
     (HasType
      (FStar.List.Tot.Base.splitAt.fuel_instrumented @u0 @u1 @x2 @x3 @x4)
      (FStar.Pervasives.Native.tuple2 @u1 @u1 (Prims.list @u1 @x2) (Prims.list @u1 @x2))))
    :pattern ((FStar.List.Tot.Base.splitAt.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.List.Tot.Base.splitAt.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.splitAt.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.OrdSet.last_direct; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(50,8-50,19); use=FStar.OrdSet.fst(50,8-50,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (FStar.OrdSet.cmp @x1))
      (HasType @x3 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x1 @x2)))
     (HasType
      (FStar.OrdSet.last_direct.fuel_instrumented @u0 @x1 @x2 @x3)
      (Tm_refine_bcb8996492e8d0a8e27072ed034cce77 @x1 @x2 @x3)))
    :pattern ((FStar.OrdSet.last_direct.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.OrdSet.last_direct.fuel_instrumented))
  :named token_correspondence_FStar.OrdSet.last_direct.fuel_instrumented))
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
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.hd; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(39,4-39,6); use=FStar.List.Tot.Base.fst(39,4-39,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (FStar.List.Tot.Base.hd @u0 @x1 @x2) @x1))
    :pattern ((FStar.List.Tot.Base.hd @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.hd))
  :named typing_FStar.List.Tot.Base.hd))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.splitAt; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(464,8-464,15); use=FStar.List.Tot.Base.fst(464,8-464,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.nat) (HasType @x3 (Prims.list @u0 @x1)))
     (HasType
      (FStar.List.Tot.Base.splitAt @u0 @x1 @x2 @x3)
      (FStar.Pervasives.Native.tuple2 @u0 @u0 (Prims.list @u0 @x1) (Prims.list @u0 @x1))))
    :pattern ((FStar.List.Tot.Base.splitAt @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.splitAt))
  :named typing_FStar.List.Tot.Base.splitAt))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.unsnoc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(483,4-483,10); use=FStar.List.Tot.Base.fst(483,4-483,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_ad19d4e5d45babbd9c988fd76538d83c @u0 @x1)))
     (HasType
      (FStar.List.Tot.Base.unsnoc @u0 @x1 @x2)
      (FStar.Pervasives.Native.tuple2 @u0 @u0 (Prims.list @u0 @x1) @x1)))
    :pattern ((FStar.List.Tot.Base.unsnoc @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.unsnoc))
  :named typing_FStar.List.Tot.Base.unsnoc))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.last_direct; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(50,8-50,19); use=FStar.OrdSet.fst(50,8-50,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1)))
     (HasType
      (FStar.OrdSet.last_direct @x0 @x1 @x2)
      (Tm_refine_bcb8996492e8d0a8e27072ed034cce77 @x0 @x1 @x2)))
    :pattern ((FStar.OrdSet.last_direct @x0 @x1 @x2))
    :qid typing_FStar.OrdSet.last_direct))
  :named typing_FStar.OrdSet.last_direct))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.last_lib; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(56,4-56,12); use=FStar.OrdSet.fst(56,4-56,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1)))
     (HasType (FStar.OrdSet.last_lib @x0 @x1 @x2) @x0))
    :pattern ((FStar.OrdSet.last_lib @x0 @x1 @x2))
    :qid typing_FStar.OrdSet.last_lib))
  :named typing_FStar.OrdSet.last_lib))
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
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)





; _: ordset a f -> prop
(declare-fun Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 (Term Term) Term)
; kinding_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(23,35-23,53); use=FStar.OrdSet.fst(60,41-61,73)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924))
  :named kinding_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(23,35-23,53); use=FStar.OrdSet.fst(60,41-61,73)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x2 @x3)))
    :qid FStar.OrdSet_pre_typing_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924))
  :named FStar.OrdSet_pre_typing_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924))
; interpretation_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(23,35-23,53); use=FStar.OrdSet.fst(60,41-61,73)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x1 @x2))
     (and
      ;; def=FStar.OrdSet.fst(23,35-23,53); use=FStar.OrdSet.fst(60,41-61,73)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.OrdSet.ordset @x1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.OrdSet_interpretation_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x1 @x2)))
    :qid FStar.OrdSet_interpretation_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924))
  :named FStar.OrdSet_interpretation_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924))
(declare-fun Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(24,36-24,60); use=FStar.OrdSet.fst(60,41-60,57)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))
  :named refinement_kinding_Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(24,36-24,60); use=FStar.OrdSet.fst(60,41-60,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.OrdSet.ordset @x2 @x3))
      ;; def=FStar.OrdSet.fst(24,51-24,58); use=FStar.OrdSet.fst(60,41-60,57)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))
  :named refinement_interpretation_Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))
; haseq for Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(24,36-24,60); use=FStar.OrdSet.fst(60,41-60,57)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1))))
    :qid haseqTm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))
  :named haseqTm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))

(declare-fun Tm_abs_46c0776bb1d22b10347dfe438e377d5f (Term Term) Term)
; typing_Tm_abs_46c0776bb1d22b10347dfe438e377d5f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(61,14-61,70); use=FStar.OrdSet.fst(61,14-61,70)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_46c0776bb1d22b10347dfe438e377d5f @x0 @x1)
     (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x0 @x1))
    :pattern ((Tm_abs_46c0776bb1d22b10347dfe438e377d5f @x0 @x1))
    :qid typing_Tm_abs_46c0776bb1d22b10347dfe438e377d5f))
  :named typing_Tm_abs_46c0776bb1d22b10347dfe438e377d5f))
; interpretation_Tm_abs_46c0776bb1d22b10347dfe438e377d5f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(61,14-61,70); use=FStar.OrdSet.fst(61,14-61,70)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_46c0776bb1d22b10347dfe438e377d5f @x1 @x2) @x0)
     (let ((@lb3 (Prims.op_disEquality (Prims.list U_zero @x1) @x0 (Prims.Nil U_zero @x1))))
      (ite
       (= @lb3 (BoxBool true))
       (Prims.b2t
        (Prims.op_Equality
         @x1
         (FStar.OrdSet.last_direct @x1 @x2 @x0)
         (FStar.OrdSet.last_lib @x1 @x2 @x0)))
       Prims.l_True)))
    :pattern ((ApplyTT (Tm_abs_46c0776bb1d22b10347dfe438e377d5f @x1 @x2) @x0))
    :qid interpretation_Tm_abs_46c0776bb1d22b10347dfe438e377d5f))
  :named interpretation_Tm_abs_46c0776bb1d22b10347dfe438e377d5f))
; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.OrdSet.cmp a)
;   (s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.OrdSet.last_direct s = FStar.OrdSet.last_lib s ==> p pure_result) ==>
;     (forall (p: FStar.OrdSet.ordset a f).
;         (* - Could not prove post-condition *)
;         Prims.hasEq (Prims.list a) /\
;         (forall (return_val: Prims.eqtype).
;             return_val == Prims.list a ==>
;             (forall (any_result: Prims.bool).
;                 p <> [] == any_result ==>
;                 (forall (k: Prims.pure_post Prims.prop).
;                     (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;                     p <> [] == true ==>
;                     p <> FStar.OrdSet.empty /\
;                     (forall (any_result: FStar.OrdSet.ordset a f).
;                         p == any_result ==>
;                         (forall (any_result:
;                             x:
;                             a{FStar.OrdSet.mem x p /\ (forall (z: a{FStar.OrdSet.mem z p}). f z x)})
;                           .
;                             FStar.OrdSet.last_direct p == any_result ==>
;                             (forall (return_val:
;                                 x:
;                                 a
;                                   { FStar.OrdSet.mem x p /\
;                                     (forall (z: a{FStar.OrdSet.mem z p}). f z x) }).
;                                 return_val == FStar.OrdSet.last_direct p ==>
;                                 FStar.OrdSet.last_direct p == return_val ==> p <> FStar.OrdSet.empty
;                             ))))))) /\
;     (forall (any_result: (_: FStar.OrdSet.ordset a f -> Prims.prop)).
;         (fun p ->
;             (match p <> [] with
;               | true -> FStar.OrdSet.last_direct p = FStar.OrdSet.last_lib p
;               | _ -> Prims.l_True)
;             <:
;             Prims.prop) ==
;         any_result ==>
;         (forall (l: FStar.OrdSet.ordset a f {Cons? l}).
;             (match l.tl <> [] with
;               | true -> FStar.OrdSet.last_direct l.tl = FStar.OrdSet.last_lib l.tl
;               | _ -> Prims.l_True) ==>
;             (match l <> [] with
;               | true -> FStar.OrdSet.last_direct l = FStar.OrdSet.last_lib l
;               | _ -> Prims.l_True)) /\
;         (forall (pure_result: Prims.unit).
;             (match s <> [] with
;               | true -> FStar.OrdSet.last_direct s = FStar.OrdSet.last_lib s
;               | _ -> Prims.l_True) ==>
;             p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let last_eq’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.OrdSet.cmp @x0))
       (HasType @x2 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(60,41-61,73)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.OrdSet.fst(60,10-60,38); use=FStar.OrdSet.fst(60,41-61,73)
              (or
               label_2
               ;; def=FStar.OrdSet.fst(60,10-60,38); use=FStar.OrdSet.fst(60,41-61,73)
               (= (FStar.OrdSet.last_direct @x0 @x1 @x2) (FStar.OrdSet.last_lib @x0 @x1 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(60,41-61,73)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(60,41-61,73)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(60,41-61,73)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(60,41-61,73)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(60,41-61,73)
         (and
          ;; def=FStar.OrdSet.fst(60,41-61,73); use=FStar.OrdSet.fst(60,41-61,73)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (FStar.OrdSet.ordset @x0 @x1))
             ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(61,14-61,70)
             (and
              ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(19,20-19,28)
              (or
               label_3
               ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(61,14-61,70)
               (Valid
                ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(61,14-61,70)
                (Prims.hasEq U_zero (Prims.list U_zero @x0))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.OrdSet.fst(61,14-61,70)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.eqtype)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.OrdSet.fst(61,14-61,70)
                  (= @x5 (Prims.list U_zero @x0)))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(61,14-61,70)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.bool)
                     ;; def=FStar.OrdSet.fst(61,17-61,22); use=FStar.OrdSet.fst(61,17-61,22)
                     (=
                      (Prims.op_disEquality (Prims.list U_zero @x0) @x4 (Prims.Nil U_zero @x0))
                      @x6))
                    ;; def=FStar.OrdSet.fst(60,41-61,73); use=FStar.OrdSet.fst(60,41-61,73)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 (Prims.pure_post U_zero Prims.prop))
                        ;; def=Prims.fst(368,29-368,90); use=FStar.OrdSet.fst(61,14-61,70)
                        (forall ((@x8 Term))
                         (! ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(61,14-61,70)
                          (Valid
                           ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(61,14-61,70)
                           (ApplyTT @x7 @x8))
                          :pattern ((ApplyTT @x7 @x8))
                          :qid @query.7))
                        ;; def=FStar.OrdSet.fst(61,17-61,22); use=FStar.OrdSet.fst(61,17-61,22)
                        (=
                         (Prims.op_disEquality (Prims.list U_zero @x0) @x4 (Prims.Nil U_zero @x0))
                         (BoxBool true)))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(61,14-61,70)
                       (and
                        ;; def=FStar.OrdSet.fst(50,41-50,51); use=FStar.OrdSet.fst(61,46-61,47)
                        (or
                         label_4
                         ;; def=FStar.OrdSet.fst(50,41-50,51); use=FStar.OrdSet.fst(61,46-61,47)
                         (not (= @x4 (FStar.OrdSet.empty @x0 @x1))))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(61,14-61,70)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 (FStar.OrdSet.ordset @x0 @x1))
                            ;; def=FStar.OrdSet.fst(50,27-61,10); use=FStar.OrdSet.fst(61,14-61,70)
                            (= @x4 @x8))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(61,14-61,70)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 (Tm_refine_bcb8996492e8d0a8e27072ed034cce77 @x0 @x1 @x4))
                               ;; def=FStar.OrdSet.fst(51,4-61,47); use=FStar.OrdSet.fst(61,28-61,47)
                               (= (FStar.OrdSet.last_direct @x0 @x1 @x4) @x9))
                              ;; def=Prims.fst(322,2-322,58); use=FStar.OrdSet.fst(61,14-61,70)
                              (forall ((@x10 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x10
                                   (Tm_refine_bcb8996492e8d0a8e27072ed034cce77 @x0 @x1 @x4))
                                  ;; def=Prims.fst(322,26-322,41); use=FStar.OrdSet.fst(61,14-61,70)
                                  (= @x10 (FStar.OrdSet.last_direct @x0 @x1 @x4))
                                  ;; def=FStar.OrdSet.fst(61,14-61,70); use=FStar.OrdSet.fst(61,14-61,70)
                                  (= (FStar.OrdSet.last_direct @x0 @x1 @x4) @x10))
                                 ;; def=FStar.OrdSet.fst(56,34-56,44); use=FStar.OrdSet.fst(61,59-61,60)
                                 (or
                                  label_5
                                  ;; def=FStar.OrdSet.fst(56,34-56,44); use=FStar.OrdSet.fst(61,59-61,60)
                                  (not (= @x4 (FStar.OrdSet.empty @x0 @x1)))))
                                :qid @query.10)))
                             :qid @query.9)))
                          :qid @query.8))))
                      :qid @query.6)))
                   :qid @query.5)))
                :qid @query.4))))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(60,41-61,73)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x0 @x1))
              ;; def=FStar.OrdSet.fst(23,32-61,70); use=FStar.OrdSet.fst(60,41-61,73)
              (= (Tm_abs_46c0776bb1d22b10347dfe438e377d5f @x0 @x1) @x4))
             ;; def=Prims.fst(409,29-409,97); use=FStar.OrdSet.fst(60,41-60,57)
             (and
              ;; def=FStar.OrdSet.fst(24,28-24,85); use=FStar.OrdSet.fst(60,41-60,57)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1))
                  (let
                    ((@lb6
                      (Prims.op_disEquality
                       (Prims.list U_zero @x0)
                       (Prims.__proj__Cons__item__tl U_zero @x0 @x5)
                       (Prims.Nil U_zero @x0))))
                   (implies
                    (= @lb6 (BoxBool true))
                    ;; def=FStar.OrdSet.fst(61,28-61,60); use=FStar.OrdSet.fst(60,41-60,57)
                    (=
                     (FStar.OrdSet.last_direct @x0 @x1 (Prims.__proj__Cons__item__tl U_zero @x0 @x5))
                     (FStar.OrdSet.last_lib @x0 @x1 (Prims.__proj__Cons__item__tl U_zero @x0 @x5))))))
                 (let
                   ((@lb6 (Prims.op_disEquality (Prims.list U_zero @x0) @x5 (Prims.Nil U_zero @x0))))
                  (implies
                   (= @lb6 (BoxBool true))
                   ;; def=FStar.OrdSet.fst(61,28-61,60); use=FStar.OrdSet.fst(60,41-60,57)
                   (or
                    label_6
                    ;; def=FStar.OrdSet.fst(61,28-61,60); use=FStar.OrdSet.fst(60,41-60,57)
                    (= (FStar.OrdSet.last_direct @x0 @x1 @x5) (FStar.OrdSet.last_lib @x0 @x1 @x5))))))
                :qid @query.12))
              ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(60,41-60,57)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.unit)
                  (let
                    ((@lb6 (Prims.op_disEquality (Prims.list U_zero @x0) @x2 (Prims.Nil U_zero @x0))))
                   (implies
                    (= @lb6 (BoxBool true))
                    ;; def=FStar.OrdSet.fst(61,28-61,60); use=FStar.OrdSet.fst(60,41-60,57)
                    (= (FStar.OrdSet.last_direct @x0 @x1 @x2) (FStar.OrdSet.last_lib @x0 @x1 @x2)))))
                 ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(60,41-60,57)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(60,41-60,57)
                  (ApplyTT @x3 @x5)))
                :qid @query.13))))
            :qid @query.11))))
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

; QUERY ID: (FStar.OrdSet.last_eq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype) (f: FStar.OrdSet.cmp a).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (s: FStar.OrdSet.ordset a f).
;     (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;     Prims.hasEq (FStar.OrdSet.ordset a f)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let last_eq’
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
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
      ;; def=FStar.OrdSet.fst(60,41-61,73); use=FStar.OrdSet.fst(60,41-61,73)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
         ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(59,33-59,34)
         (or
          label_1
          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(60,41-61,73)
          (Valid
           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(60,41-61,73)
           (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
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

; QUERY ID: (FStar.OrdSet.last_eq, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype) (f: FStar.OrdSet.cmp a).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (s: FStar.OrdSet.ordset a f).
;     (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;     Prims.hasEq (FStar.OrdSet.ordset a f)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.OrdSet.last’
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
   ;; def=FStar.OrdSet.fsti(47,0-48,56); use=FStar.OrdSet.fsti(47,0-48,56)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
      ;; def=FStar.OrdSet.fsti(47,13-48,56); use=FStar.OrdSet.fsti(47,13-48,56)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
         ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(47,47-47,48)
         (or
          label_1
          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(47,47-47,48)
          (Valid
           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(47,47-47,48)
           (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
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

; QUERY ID: (FStar.OrdSet.last, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.OrdSet.cmp a)
;   (s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty}).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     FStar.OrdSet.last_direct s = FStar.OrdSet.last_lib s ==>
;     (forall (z: a{FStar.OrdSet.mem z s}). f z (FStar.OrdSet.last_lib s)) /\
;     FStar.OrdSet.mem (FStar.OrdSet.last_lib s) s
; Context: While encoding a query
; While typechecking the top-level declaration ‘let last’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.OrdSet.cmp @x0))
       (HasType @x2 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(63,19-63,26)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 Prims.unit)
          ;; def=FStar.OrdSet.fst(60,10-60,38); use=FStar.OrdSet.fst(63,19-63,26)
          (= (FStar.OrdSet.last_direct @x0 @x1 @x2) (FStar.OrdSet.last_lib @x0 @x1 @x2)))
         ;; def=FStar.OrdSet.fsti(48,13-48,54); use=FStar.OrdSet.fst(63,30-63,40)
         (and
          ;; def=FStar.OrdSet.fsti(48,13-48,43); use=FStar.OrdSet.fst(63,30-63,40)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (Tm_refine_00eeaf12d1610b63dba14127574fd9a7 @x0 @x1 @x2))
             ;; def=FStar.OrdSet.fsti(48,37-48,42); use=FStar.OrdSet.fst(63,30-63,40)
             (or
              label_1
              ;; def=FStar.OrdSet.fsti(48,37-48,42); use=FStar.OrdSet.fst(63,30-63,40)
              (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x4) (FStar.OrdSet.last_lib @x0 @x1 @x2)))))
            :qid @query.2))
          ;; def=FStar.OrdSet.fsti(48,47-48,54); use=FStar.OrdSet.fst(63,30-63,40)
          (or
           label_2
           ;; def=FStar.OrdSet.fsti(48,47-48,54); use=FStar.OrdSet.fst(63,30-63,40)
           (BoxBool_proj_0 (FStar.OrdSet.mem @x0 @x1 (FStar.OrdSet.last_lib @x0 @x1 @x2) @x2)))))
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

; QUERY ID: (FStar.OrdSet.last, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype) (f: FStar.OrdSet.cmp a).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (s: FStar.OrdSet.ordset a f).
;     (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;     Prims.hasEq (FStar.OrdSet.ordset a f)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let last’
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
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
      ;; def=FStar.OrdSet.fst(63,19-63,40); use=FStar.OrdSet.fst(63,19-63,40)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
         ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(63,4-63,8)
         (or
          label_1
          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(63,19-63,40)
          (Valid
           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(63,19-63,40)
           (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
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

; QUERY ID: (FStar.OrdSet.last, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.OrdSet.head (Term Term Term) Term)
(declare-fun FStar.OrdSet.last (Term Term Term) Term)
(declare-fun Prims.__proj__Cons__item__hd (Universe Term Term) Term)
(declare-fun Tm_refine_4f23798424743439cfd1a6dbbdfab8b5 (Term Term Term) Term)
; Equation for FStar.OrdSet.head
;;; Fact-ids: Name FStar.OrdSet.head; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(43,4-43,8); use=FStar.OrdSet.fst(43,4-43,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.OrdSet.head @x0 @x1 @x2) (Prims.__proj__Cons__item__hd U_zero @x0 @x2))
    :pattern ((FStar.OrdSet.head @x0 @x1 @x2))
    :qid equation_FStar.OrdSet.head))
  :named equation_FStar.OrdSet.head))
; Equation for FStar.OrdSet.last
;;; Fact-ids: Name FStar.OrdSet.last; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(63,4-63,8); use=FStar.OrdSet.fst(63,4-63,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.OrdSet.last @x0 @x1 @x2) (FStar.OrdSet.last_lib @x0 @x1 @x2))
    :pattern ((FStar.OrdSet.last @x0 @x1 @x2))
    :qid equation_FStar.OrdSet.last))
  :named equation_FStar.OrdSet.last))
; haseq for Tm_refine_4f23798424743439cfd1a6dbbdfab8b5
;;; Fact-ids: Name FStar.OrdSet.last; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(48,8-48,56); use=FStar.OrdSet.fst(63,4-63,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4f23798424743439cfd1a6dbbdfab8b5 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero @x0)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4f23798424743439cfd1a6dbbdfab8b5 @x0 @x1 @x2))))
    :qid haseqTm_refine_4f23798424743439cfd1a6dbbdfab8b5))
  :named haseqTm_refine_4f23798424743439cfd1a6dbbdfab8b5))
; Projector equation
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,11-578,13); use=Prims.fst(578,11-578,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.__proj__Cons__item__hd @u0 @x1 @x2) (Prims.Cons_@hd @x2))
    :pattern ((Prims.__proj__Cons__item__hd @u0 @x1 @x2))
    :qid proj_equation_Prims.Cons_@hd))
  :named proj_equation_Prims.Cons_@hd))
; refinement_interpretation
;;; Fact-ids: Name FStar.OrdSet.last; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(48,8-48,56); use=FStar.OrdSet.fst(63,4-63,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4f23798424743439cfd1a6dbbdfab8b5 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x2)
      ;; def=FStar.OrdSet.fsti(48,13-48,43); use=FStar.OrdSet.fst(63,4-63,8)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_00eeaf12d1610b63dba14127574fd9a7 @x2 @x3 @x4))
         ;; def=FStar.OrdSet.fsti(48,37-48,42); use=FStar.OrdSet.fst(63,4-63,8)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x3 @x5) @x1)))
        :qid refinement_interpretation_Tm_refine_4f23798424743439cfd1a6dbbdfab8b5.1))
      ;; def=FStar.OrdSet.fsti(48,47-48,54); use=FStar.OrdSet.fst(63,4-63,8)
      (BoxBool_proj_0 (FStar.OrdSet.mem @x2 @x3 @x1 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4f23798424743439cfd1a6dbbdfab8b5 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_4f23798424743439cfd1a6dbbdfab8b5))
  :named refinement_interpretation_Tm_refine_4f23798424743439cfd1a6dbbdfab8b5))
; refinement kinding
;;; Fact-ids: Name FStar.OrdSet.last; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(48,8-48,56); use=FStar.OrdSet.fst(63,4-63,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4f23798424743439cfd1a6dbbdfab8b5 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4f23798424743439cfd1a6dbbdfab8b5 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4f23798424743439cfd1a6dbbdfab8b5))
  :named refinement_kinding_Tm_refine_4f23798424743439cfd1a6dbbdfab8b5))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.head; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(43,4-43,8); use=FStar.OrdSet.fst(43,4-43,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1)))
     (HasType (FStar.OrdSet.head @x0 @x1 @x2) @x0))
    :pattern ((FStar.OrdSet.head @x0 @x1 @x2))
    :qid typing_FStar.OrdSet.head))
  :named typing_FStar.OrdSet.head))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.last; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(63,4-63,8); use=FStar.OrdSet.fst(63,4-63,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1)))
     (HasType
      (FStar.OrdSet.last @x0 @x1 @x2)
      (Tm_refine_4f23798424743439cfd1a6dbbdfab8b5 @x0 @x1 @x2)))
    :pattern ((FStar.OrdSet.last @x0 @x1 @x2))
    :qid typing_FStar.OrdSet.last))
  :named typing_FStar.OrdSet.last))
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
(push) ;; push{1
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; f : FStar.OrdSet.cmp a (FStar.OrdSet.cmp a)
(declare-fun x_8ef5587a6264fd81b0d3cac747e5a773_1 () Term)
; binder_x_8ef5587a6264fd81b0d3cac747e5a773_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_8ef5587a6264fd81b0d3cac747e5a773_1
   (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_8ef5587a6264fd81b0d3cac747e5a773_1))
; s : s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty} (s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty})
(declare-fun x_6d68efba385d9e1b939b5b0953db83c7_2 () Term)
(declare-fun Tm_refine_31eef98c6817ee5a89996faf2141219a () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_31eef98c6817ee5a89996faf2141219a (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_31eef98c6817ee5a89996faf2141219a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(65,26-65,53); use=FStar.OrdSet.fst(65,26-65,53)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_31eef98c6817ee5a89996faf2141219a)
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.OrdSet.ordset
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_8ef5587a6264fd81b0d3cac747e5a773_1))
      ;; def=FStar.OrdSet.fst(65,41-65,51); use=FStar.OrdSet.fst(65,41-65,51)
      (not
       (=
        @x1
        (FStar.OrdSet.empty
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_8ef5587a6264fd81b0d3cac747e5a773_1)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_31eef98c6817ee5a89996faf2141219a))
    :qid refinement_interpretation_Tm_refine_31eef98c6817ee5a89996faf2141219a))
  :named refinement_interpretation_Tm_refine_31eef98c6817ee5a89996faf2141219a))
; haseq for Tm_refine_31eef98c6817ee5a89996faf2141219a
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_31eef98c6817ee5a89996faf2141219a))
   (Valid
    (Prims.hasEq
     U_zero
     (FStar.OrdSet.ordset x_9cd1733a5204f989dbb2f01d5984df93_0 x_8ef5587a6264fd81b0d3cac747e5a773_1))))
  :named haseqTm_refine_31eef98c6817ee5a89996faf2141219a))
; binder_x_6d68efba385d9e1b939b5b0953db83c7_2
;;; Fact-ids: 
(assert
 (! (HasType x_6d68efba385d9e1b939b5b0953db83c7_2 Tm_refine_31eef98c6817ee5a89996faf2141219a)
  :named binder_x_6d68efba385d9e1b939b5b0953db83c7_2))
(declare-fun Tm_refine_3de3489ff39117903a3fcf04e323993d (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(65,21-71,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_3de3489ff39117903a3fcf04e323993d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_3de3489ff39117903a3fcf04e323993d @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3de3489ff39117903a3fcf04e323993d))
  :named refinement_kinding_Tm_refine_3de3489ff39117903a3fcf04e323993d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(65,21-71,44)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3de3489ff39117903a3fcf04e323993d @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.OrdSet.ordset @x2 @x3))
      ;; def=FStar.OrdSet.fst(65,41-65,51); use=FStar.OrdSet.fst(65,41-65,51)
      (not (= @x1 (FStar.OrdSet.empty @x2 @x3)))
      ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(65,21-71,44)
      ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(65,21-71,44)
      (or
       ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(69,2-71,44)
       (Valid
        ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(69,2-71,44)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         @x2
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(65,21-71,44)
       (and
        ;; def=FStar.OrdSet.fst(65,21-65,22); use=FStar.OrdSet.fst(65,21-65,22)
        (Valid
         ;; def=FStar.OrdSet.fst(65,21-65,22); use=FStar.OrdSet.fst(65,21-65,22)
         (Prims.op_Equals_Equals_Equals
          (U_succ U_zero)
          Prims.eqtype
          Prims.eqtype
          @x2
          x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.OrdSet.fst(65,24-71,44); use=FStar.OrdSet.fst(65,24-71,44)
        (or
         ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(69,2-71,44)
         (Valid
          ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(69,2-71,44)
          (Prims.precedes
           U_zero
           U_zero
           (FStar.OrdSet.cmp @x2)
           (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
           @x3
           x_8ef5587a6264fd81b0d3cac747e5a773_1))
         ;; def=FStar.OrdSet.fst(65,24-71,44); use=FStar.OrdSet.fst(65,24-71,44)
         (and
          ;; def=FStar.OrdSet.fst(65,24-65,25); use=FStar.OrdSet.fst(65,24-65,25)
          (Valid
           ;; def=FStar.OrdSet.fst(65,24-65,25); use=FStar.OrdSet.fst(65,24-65,25)
           (Prims.op_Equals_Equals_Equals
            U_zero
            (FStar.OrdSet.cmp @x2)
            (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
            @x3
            x_8ef5587a6264fd81b0d3cac747e5a773_1))
          ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(69,2-71,44)
          (Valid
           ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(69,2-71,44)
           (Prims.precedes
            U_zero
            U_zero
            (FStar.OrdSet.ordset @x2 @x3)
            (FStar.OrdSet.ordset
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_8ef5587a6264fd81b0d3cac747e5a773_1)
            @x1
            x_6d68efba385d9e1b939b5b0953db83c7_2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3de3489ff39117903a3fcf04e323993d @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_3de3489ff39117903a3fcf04e323993d))
  :named refinement_interpretation_Tm_refine_3de3489ff39117903a3fcf04e323993d))
; haseq for Tm_refine_3de3489ff39117903a3fcf04e323993d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(65,21-71,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3de3489ff39117903a3fcf04e323993d @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_3de3489ff39117903a3fcf04e323993d @x0 @x1))))
    :qid haseqTm_refine_3de3489ff39117903a3fcf04e323993d))
  :named haseqTm_refine_3de3489ff39117903a3fcf04e323993d))
(declare-fun FStar.OrdSet.liat_direct (Term Term Term) Term)

(declare-fun Tm_refine_4120e8e24add6e16b0b8fe648f1688be (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(65,56-68,4); use=FStar.OrdSet.fst(65,56-68,4)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4120e8e24add6e16b0b8fe648f1688be @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4120e8e24add6e16b0b8fe648f1688be @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4120e8e24add6e16b0b8fe648f1688be))
  :named refinement_kinding_Tm_refine_4120e8e24add6e16b0b8fe648f1688be))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(65,56-68,4); use=FStar.OrdSet.fst(65,56-68,4)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4120e8e24add6e16b0b8fe648f1688be @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.OrdSet.ordset @x2 @x3))
      ;; def=FStar.OrdSet.fst(66,4-66,52); use=FStar.OrdSet.fst(66,4-66,52)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x2)
         ;; def=FStar.OrdSet.fst(66,15-66,51); use=FStar.OrdSet.fst(66,15-66,51)
         (=
          (FStar.OrdSet.mem @x2 @x3 @x5 @x1)
          (Prims.op_AmpAmp
           (FStar.OrdSet.mem @x2 @x3 @x5 @x4)
           (Prims.op_disEquality @x2 @x5 (FStar.OrdSet.last @x2 @x3 @x4)))))
        :qid refinement_interpretation_Tm_refine_4120e8e24add6e16b0b8fe648f1688be.1))
      (let
        ((@lb5
          (Prims.op_disEquality
           (FStar.OrdSet.ordset @x2 @x3)
           (FStar.OrdSet.tail @x2 @x3 @x4)
           (FStar.OrdSet.empty @x2 @x3))))
       (implies
        (= @lb5 (BoxBool true))
        ;; def=FStar.OrdSet.fst(67,29-67,44); use=FStar.OrdSet.fst(67,29-67,44)
        (= (FStar.OrdSet.head @x2 @x3 @x4) (FStar.OrdSet.head @x2 @x3 @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4120e8e24add6e16b0b8fe648f1688be @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_4120e8e24add6e16b0b8fe648f1688be))
  :named refinement_interpretation_Tm_refine_4120e8e24add6e16b0b8fe648f1688be))
; haseq for Tm_refine_4120e8e24add6e16b0b8fe648f1688be
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(65,56-68,4); use=FStar.OrdSet.fst(65,56-68,4)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4120e8e24add6e16b0b8fe648f1688be @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4120e8e24add6e16b0b8fe648f1688be @x0 @x1 @x2))))
    :qid haseqTm_refine_4120e8e24add6e16b0b8fe648f1688be))
  :named haseqTm_refine_4120e8e24add6e16b0b8fe648f1688be))
; s: (s: ordset a f {s <> empty}){a << a \/ a === a /\ (f << f \/ f === f /\ s << s)}   -> l:     ordset a f       { (forall (x: a). mem x l = (mem x s && x <> last s)) /\         (match tail s <> empty with           | true -> head s = head l           | _ -> l_True) }
(declare-fun Tm_arrow_70efb6d76fa29166f0245e767b85a5ad () Term)
; kinding_Tm_arrow_70efb6d76fa29166f0245e767b85a5ad
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_70efb6d76fa29166f0245e767b85a5ad (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_70efb6d76fa29166f0245e767b85a5ad))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(65,21-71,44)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_70efb6d76fa29166f0245e767b85a5ad)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_70efb6d76fa29166f0245e767b85a5ad))
    :qid FStar.OrdSet_pre_typing_Tm_arrow_70efb6d76fa29166f0245e767b85a5ad))
  :named FStar.OrdSet_pre_typing_Tm_arrow_70efb6d76fa29166f0245e767b85a5ad))
; interpretation_Tm_arrow_70efb6d76fa29166f0245e767b85a5ad
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(65,21-71,44)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_70efb6d76fa29166f0245e767b85a5ad)
     (and
      ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(65,21-71,44)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (FStar.OrdSet.cmp @x1))
          (HasType @x3 (Tm_refine_3de3489ff39117903a3fcf04e323993d @x1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)
          (Tm_refine_4120e8e24add6e16b0b8fe648f1688be @x1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.OrdSet_interpretation_Tm_arrow_70efb6d76fa29166f0245e767b85a5ad.1))
      (IsTotFun @x0)
      ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(65,21-71,44)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.OrdSet_interpretation_Tm_arrow_70efb6d76fa29166f0245e767b85a5ad.2))
      ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(65,21-71,44)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 (FStar.OrdSet.cmp @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.OrdSet_interpretation_Tm_arrow_70efb6d76fa29166f0245e767b85a5ad.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_70efb6d76fa29166f0245e767b85a5ad))
    :qid FStar.OrdSet_interpretation_Tm_arrow_70efb6d76fa29166f0245e767b85a5ad))
  :named FStar.OrdSet_interpretation_Tm_arrow_70efb6d76fa29166f0245e767b85a5ad))
(declare-fun FStar.OrdSet.liat_direct@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(65,8-65,19); use=FStar.OrdSet.fst(65,8-65,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.OrdSet.liat_direct@tok @x0) @x1) @x2)
     (FStar.OrdSet.liat_direct @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT FStar.OrdSet.liat_direct@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.OrdSet.liat_direct))
  :named token_correspondence_FStar.OrdSet.liat_direct))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(65,8-65,19); use=FStar.OrdSet.fst(65,8-65,19)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.OrdSet.liat_direct@tok Tm_arrow_70efb6d76fa29166f0245e767b85a5ad))
     ;; def=FStar.OrdSet.fst(65,8-65,19); use=FStar.OrdSet.fst(65,8-65,19)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.OrdSet.liat_direct@tok @x1) @x2) @x3)
        (FStar.OrdSet.liat_direct @x1 @x2 @x3))
       :pattern ((FStar.OrdSet.liat_direct @x1 @x2 @x3))
       :qid function_token_typing_FStar.OrdSet.liat_direct.1)))
    :pattern ((ApplyTT @x0 FStar.OrdSet.liat_direct@tok))
    :qid function_token_typing_FStar.OrdSet.liat_direct))
  :named function_token_typing_FStar.OrdSet.liat_direct))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(65,8-65,19); use=FStar.OrdSet.fst(65,8-65,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (Tm_refine_3de3489ff39117903a3fcf04e323993d @x0 @x1)))
     (HasType
      (FStar.OrdSet.liat_direct @x0 @x1 @x2)
      (Tm_refine_4120e8e24add6e16b0b8fe648f1688be @x0 @x1 @x2)))
    :pattern ((FStar.OrdSet.liat_direct @x0 @x1 @x2))
    :qid typing_FStar.OrdSet.liat_direct))
  :named typing_FStar.OrdSet.liat_direct))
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
(declare-fun Tm_refine_82c434a48acf9011235141267fec0349 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_82c434a48acf9011235141267fec0349 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_82c434a48acf9011235141267fec0349))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(65,56-68,4); use=FStar.OrdSet.fst(69,2-71,44)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_82c434a48acf9011235141267fec0349)
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.OrdSet.ordset
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_8ef5587a6264fd81b0d3cac747e5a773_1))
      ;; def=FStar.OrdSet.fst(66,4-66,52); use=FStar.OrdSet.fst(69,2-71,44)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
         ;; def=FStar.OrdSet.fst(66,15-66,51); use=FStar.OrdSet.fst(69,2-71,44)
         (=
          (FStar.OrdSet.mem
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_8ef5587a6264fd81b0d3cac747e5a773_1
           @x2
           @x1)
          (Prims.op_AmpAmp
           (FStar.OrdSet.mem
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_8ef5587a6264fd81b0d3cac747e5a773_1
            @x2
            x_6d68efba385d9e1b939b5b0953db83c7_2)
           (Prims.op_disEquality
            x_9cd1733a5204f989dbb2f01d5984df93_0
            @x2
            (FStar.OrdSet.last
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_8ef5587a6264fd81b0d3cac747e5a773_1
             x_6d68efba385d9e1b939b5b0953db83c7_2)))))
        :qid refinement_interpretation_Tm_refine_82c434a48acf9011235141267fec0349.1))
      (let
        ((@lb2
          (Prims.op_disEquality
           (FStar.OrdSet.ordset
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_8ef5587a6264fd81b0d3cac747e5a773_1)
           (FStar.OrdSet.tail
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_8ef5587a6264fd81b0d3cac747e5a773_1
            x_6d68efba385d9e1b939b5b0953db83c7_2)
           (FStar.OrdSet.empty
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_8ef5587a6264fd81b0d3cac747e5a773_1))))
       (implies
        (= @lb2 (BoxBool true))
        ;; def=FStar.OrdSet.fst(67,29-67,44); use=FStar.OrdSet.fst(69,2-71,44)
        (=
         (FStar.OrdSet.head
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_8ef5587a6264fd81b0d3cac747e5a773_1
          x_6d68efba385d9e1b939b5b0953db83c7_2)
         (FStar.OrdSet.head
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_8ef5587a6264fd81b0d3cac747e5a773_1
          @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_82c434a48acf9011235141267fec0349))
    :qid refinement_interpretation_Tm_refine_82c434a48acf9011235141267fec0349))
  :named refinement_interpretation_Tm_refine_82c434a48acf9011235141267fec0349))
; haseq for Tm_refine_82c434a48acf9011235141267fec0349
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_82c434a48acf9011235141267fec0349))
   (Valid
    (Prims.hasEq
     U_zero
     (FStar.OrdSet.ordset x_9cd1733a5204f989dbb2f01d5984df93_0 x_8ef5587a6264fd81b0d3cac747e5a773_1))))
  :named haseqTm_refine_82c434a48acf9011235141267fec0349))
(declare-fun Tm_refine_173c1a00d12814f17012e802dd6236f9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_173c1a00d12814f17012e802dd6236f9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_173c1a00d12814f17012e802dd6236f9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(71,19-71,30)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_173c1a00d12814f17012e802dd6236f9)
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.OrdSet.ordset
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_8ef5587a6264fd81b0d3cac747e5a773_1))
      ;; def=FStar.OrdSet.fst(65,41-65,51); use=FStar.OrdSet.fst(71,19-71,30)
      (not
       (=
        @x1
        (FStar.OrdSet.empty
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_8ef5587a6264fd81b0d3cac747e5a773_1)))
      ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(71,19-71,30)
      ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(71,19-71,30)
      (or
       ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(71,19-71,30)
       (Valid
        ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(71,19-71,30)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(71,19-71,30)
       (Valid
        ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(71,19-71,30)
        (Prims.precedes
         U_zero
         U_zero
         (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
         (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
         x_8ef5587a6264fd81b0d3cac747e5a773_1
         x_8ef5587a6264fd81b0d3cac747e5a773_1))
       ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(71,19-71,30)
       (Valid
        ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(71,19-71,30)
        (Prims.precedes
         U_zero
         U_zero
         (FStar.OrdSet.ordset
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_8ef5587a6264fd81b0d3cac747e5a773_1)
         (FStar.OrdSet.ordset
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_8ef5587a6264fd81b0d3cac747e5a773_1)
         @x1
         x_6d68efba385d9e1b939b5b0953db83c7_2)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_173c1a00d12814f17012e802dd6236f9))
    :qid refinement_interpretation_Tm_refine_173c1a00d12814f17012e802dd6236f9))
  :named refinement_interpretation_Tm_refine_173c1a00d12814f17012e802dd6236f9))
; haseq for Tm_refine_173c1a00d12814f17012e802dd6236f9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_173c1a00d12814f17012e802dd6236f9))
   (Valid
    (Prims.hasEq
     U_zero
     (FStar.OrdSet.ordset x_9cd1733a5204f989dbb2f01d5984df93_0 x_8ef5587a6264fd81b0d3cac747e5a773_1))))
  :named haseqTm_refine_173c1a00d12814f17012e802dd6236f9))
(declare-fun Tm_refine_0c654ec94fb04a4b31f11fe5792a5116 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(65,56-68,4); use=FStar.OrdSet.fst(69,2-71,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0c654ec94fb04a4b31f11fe5792a5116 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0c654ec94fb04a4b31f11fe5792a5116 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0c654ec94fb04a4b31f11fe5792a5116))
  :named refinement_kinding_Tm_refine_0c654ec94fb04a4b31f11fe5792a5116))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(65,56-68,4); use=FStar.OrdSet.fst(69,2-71,44)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0c654ec94fb04a4b31f11fe5792a5116 @x2 @x3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.OrdSet.ordset
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_8ef5587a6264fd81b0d3cac747e5a773_1))
      ;; def=FStar.OrdSet.fst(66,4-66,52); use=FStar.OrdSet.fst(69,2-71,44)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 x_9cd1733a5204f989dbb2f01d5984df93_0)
         ;; def=FStar.OrdSet.fst(66,15-66,51); use=FStar.OrdSet.fst(69,2-71,44)
         (=
          (FStar.OrdSet.mem
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_8ef5587a6264fd81b0d3cac747e5a773_1
           @x4
           @x1)
          (Prims.op_AmpAmp
           (FStar.OrdSet.mem
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_8ef5587a6264fd81b0d3cac747e5a773_1
            @x4
            (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3))
           (Prims.op_disEquality
            x_9cd1733a5204f989dbb2f01d5984df93_0
            @x4
            (FStar.OrdSet.last
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_8ef5587a6264fd81b0d3cac747e5a773_1
             (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3))))))
        :qid refinement_interpretation_Tm_refine_0c654ec94fb04a4b31f11fe5792a5116.1))
      (let
        ((@lb4
          (Prims.op_disEquality
           (FStar.OrdSet.ordset
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_8ef5587a6264fd81b0d3cac747e5a773_1)
           (FStar.OrdSet.tail
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_8ef5587a6264fd81b0d3cac747e5a773_1
            (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3))
           (FStar.OrdSet.empty
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_8ef5587a6264fd81b0d3cac747e5a773_1))))
       (implies
        (= @lb4 (BoxBool true))
        ;; def=FStar.OrdSet.fst(67,29-67,44); use=FStar.OrdSet.fst(69,2-71,44)
        (=
         (FStar.OrdSet.head
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_8ef5587a6264fd81b0d3cac747e5a773_1
          (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3))
         (FStar.OrdSet.head
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_8ef5587a6264fd81b0d3cac747e5a773_1
          @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0c654ec94fb04a4b31f11fe5792a5116 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0c654ec94fb04a4b31f11fe5792a5116))
  :named refinement_interpretation_Tm_refine_0c654ec94fb04a4b31f11fe5792a5116))
; haseq for Tm_refine_0c654ec94fb04a4b31f11fe5792a5116
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(65,56-68,4); use=FStar.OrdSet.fst(69,2-71,44)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0c654ec94fb04a4b31f11fe5792a5116 @x0 @x1)))
     (Valid
      (Prims.hasEq
       U_zero
       (FStar.OrdSet.ordset
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_8ef5587a6264fd81b0d3cac747e5a773_1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0c654ec94fb04a4b31f11fe5792a5116 @x0 @x1))))
    :qid haseqTm_refine_0c654ec94fb04a4b31f11fe5792a5116))
  :named haseqTm_refine_0c654ec94fb04a4b31f11fe5792a5116))


; Encoding query formula : (forall (l: FStar.OrdSet.ordset a f).
;     (forall (x: a). FStar.OrdSet.mem x l = (FStar.OrdSet.mem x s && x <> FStar.OrdSet.last s)) ==>
;     Prims.hasEq (FStar.OrdSet.ordset a f) /\
;     (forall (return_val: Prims.eqtype).
;         return_val == FStar.OrdSet.ordset a f ==>
;         (forall (any_result: Prims.bool).
;             FStar.OrdSet.tail s <> FStar.OrdSet.empty == any_result ==>
;             (forall (k: Prims.pure_post Prims.prop).
;                 (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;                 FStar.OrdSet.tail s <> FStar.OrdSet.empty == true ==> l <> FStar.OrdSet.empty)))) /\
; (forall (k:
;     Prims.pure_post (l:
;         FStar.OrdSet.ordset a f
;           { (forall (x: a).
;                 FStar.OrdSet.mem x l = (FStar.OrdSet.mem x s && x <> FStar.OrdSet.last s)) /\
;             (match FStar.OrdSet.tail s <> FStar.OrdSet.empty with
;               | true -> FStar.OrdSet.head s = FStar.OrdSet.head l
;               | _ -> Prims.l_True) })).
;     (forall (x:
;         l:
;         FStar.OrdSet.ordset a f
;           { (forall (x: a).
;                 FStar.OrdSet.mem x l = (FStar.OrdSet.mem x s && x <> FStar.OrdSet.last s)) /\
;             (match FStar.OrdSet.tail s <> FStar.OrdSet.empty with
;               | true -> FStar.OrdSet.head s = FStar.OrdSet.head l
;               | _ -> Prims.l_True) }).
;         {:pattern Prims.guard_free (k x)}
;         k x) ==>
;     (~(Cons? s && Nil? s.tl) /\ ~(Cons? s && Cons? s.tl) ==> Prims.l_False) /\
;     (forall (b: a).
;         s == [b] ==>
;         FStar.OrdSet.sorted f [] /\
;         (forall (x: a). FStar.OrdSet.mem x [] = (FStar.OrdSet.mem x s && x <> FStar.OrdSet.last s)) /\
;         (match FStar.OrdSet.tail s <> FStar.OrdSet.empty with
;           | true -> FStar.OrdSet.head s = FStar.OrdSet.head []
;           | _ -> Prims.l_True)) /\
;     (~(Cons? s && Nil? s.tl) ==>
;       (forall (b: a) (b: a) (b: Prims.list a).
;           s == b :: b :: b ==>
;           FStar.OrdSet.sorted f (b :: b) /\ b :: b <> FStar.OrdSet.empty /\
;           (a << a \/ (f << f \/ b :: b << s)) /\
;           (forall (return_val:
;               s:
;               (s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty}){a << a \/ (f << f \/ s << s)}).
;               return_val == b :: b ==>
;               (forall (any_result:
;                   l:
;                   FStar.OrdSet.ordset a f
;                     { (forall (x: a).
;                           FStar.OrdSet.mem x l =
;                           (FStar.OrdSet.mem x (b :: b) && x <> FStar.OrdSet.last (b :: b))) /\
;                       (match FStar.OrdSet.tail (b :: b) <> FStar.OrdSet.empty with
;                         | true -> FStar.OrdSet.head (b :: b) = FStar.OrdSet.head l
;                         | _ -> Prims.l_True) }).
;                   FStar.OrdSet.liat_direct (b :: b) == any_result ==>
;                   (forall (return_val:
;                       l:
;                       FStar.OrdSet.ordset a f
;                         { (forall (x: a).
;                               FStar.OrdSet.mem x l =
;                               (FStar.OrdSet.mem x (b :: b) && x <> FStar.OrdSet.last (b :: b))) /\
;                           (match FStar.OrdSet.tail (b :: b) <> FStar.OrdSet.empty with
;                             | true -> FStar.OrdSet.head (b :: b) = FStar.OrdSet.head l
;                             | _ -> Prims.l_True) }).
;                       return_val == FStar.OrdSet.liat_direct (b :: b) ==>
;                       FStar.OrdSet.liat_direct (b :: b) == return_val ==>
;                       (forall (any_result: Prims.list a).
;                           b :: FStar.OrdSet.liat_direct (b :: b) == any_result ==>
;                           FStar.OrdSet.sorted f (b :: FStar.OrdSet.liat_direct (b :: b)) /\
;                           (forall (x: a).
;                               FStar.OrdSet.mem x (b :: FStar.OrdSet.liat_direct (b :: b)) =
;                               (FStar.OrdSet.mem x s && x <> FStar.OrdSet.last s)) /\
;                           (match FStar.OrdSet.tail s <> FStar.OrdSet.empty with
;                             | true ->
;                               FStar.OrdSet.head s =
;                               FStar.OrdSet.head (b :: FStar.OrdSet.liat_direct (b :: b))
;                             | _ -> Prims.l_True))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec liat_direct’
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
   (and
    ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(69,2-71,44)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType
         @x0
         (FStar.OrdSet.ordset
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_8ef5587a6264fd81b0d3cac747e5a773_1))
        ;; def=FStar.OrdSet.fst(66,4-66,52); use=FStar.OrdSet.fst(69,2-71,44)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=FStar.OrdSet.fst(66,15-66,51); use=FStar.OrdSet.fst(69,2-71,44)
           (=
            (FStar.OrdSet.mem
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_8ef5587a6264fd81b0d3cac747e5a773_1
             @x1
             @x0)
            (Prims.op_AmpAmp
             (FStar.OrdSet.mem
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_8ef5587a6264fd81b0d3cac747e5a773_1
              @x1
              x_6d68efba385d9e1b939b5b0953db83c7_2)
             (Prims.op_disEquality
              x_9cd1733a5204f989dbb2f01d5984df93_0
              @x1
              (FStar.OrdSet.last
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_8ef5587a6264fd81b0d3cac747e5a773_1
               x_6d68efba385d9e1b939b5b0953db83c7_2)))))
          :qid @query.1)))
       ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(69,2-71,44)
       (and
        ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(67,8-67,12)
        (or
         label_1
         ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(69,2-71,44)
         (Valid
          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(69,2-71,44)
          (Prims.hasEq
           U_zero
           (FStar.OrdSet.ordset
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_8ef5587a6264fd81b0d3cac747e5a773_1))))
        ;; def=Prims.fst(322,2-322,58); use=FStar.OrdSet.fst(69,2-71,44)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 Prims.eqtype)
            ;; def=Prims.fst(322,26-322,41); use=FStar.OrdSet.fst(69,2-71,44)
            (=
             @x1
             (FStar.OrdSet.ordset
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_8ef5587a6264fd81b0d3cac747e5a773_1)))
           ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(69,2-71,44)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.bool)
               ;; def=FStar.OrdSet.fst(67,8-67,23); use=FStar.OrdSet.fst(69,2-71,44)
               (=
                (Prims.op_disEquality
                 (FStar.OrdSet.ordset
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_8ef5587a6264fd81b0d3cac747e5a773_1)
                 (FStar.OrdSet.tail
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_8ef5587a6264fd81b0d3cac747e5a773_1
                  x_6d68efba385d9e1b939b5b0953db83c7_2)
                 (FStar.OrdSet.empty
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_8ef5587a6264fd81b0d3cac747e5a773_1))
                @x2))
              ;; def=FStar.OrdSet.fst(65,56-68,4); use=FStar.OrdSet.fst(69,2-71,44)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.pure_post U_zero Prims.prop))
                  ;; def=Prims.fst(368,29-368,90); use=FStar.OrdSet.fst(69,2-71,44)
                  (forall ((@x4 Term))
                   (! ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(69,2-71,44)
                    (Valid
                     ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(69,2-71,44)
                     (ApplyTT @x3 @x4))
                    :pattern ((ApplyTT @x3 @x4))
                    :qid @query.5))
                  ;; def=FStar.OrdSet.fst(67,8-67,23); use=FStar.OrdSet.fst(69,2-71,44)
                  (=
                   (Prims.op_disEquality
                    (FStar.OrdSet.ordset
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_8ef5587a6264fd81b0d3cac747e5a773_1)
                    (FStar.OrdSet.tail
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_8ef5587a6264fd81b0d3cac747e5a773_1
                     x_6d68efba385d9e1b939b5b0953db83c7_2)
                    (FStar.OrdSet.empty
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_8ef5587a6264fd81b0d3cac747e5a773_1))
                   (BoxBool true)))
                 ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(67,43-67,44)
                 (or
                  label_2
                  ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(69,2-71,44)
                  (not
                   (=
                    @x0
                    (FStar.OrdSet.empty
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_8ef5587a6264fd81b0d3cac747e5a773_1)))))
                :qid @query.4)))
             :qid @query.3)))
          :qid @query.2))))
      :qid @query))
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Tm_refine_82c434a48acf9011235141267fec0349))
        ;; def=Prims.fst(368,29-368,90); use=FStar.OrdSet.fst(69,2-71,44)
        (forall ((@x1 Term))
         (! ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(69,2-71,44)
          (Valid
           ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(69,2-71,44)
           (ApplyTT @x0 @x1))
          :pattern ((ApplyTT @x0 @x1))
          :qid @query.7)))
       ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(69,2-71,44)
       (and
        (implies
         ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(69,2-71,44)
         (and
          ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(69,2-71,44)
          (not
           ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(69,2-71,44)
           (and
            (BoxBool_proj_0
             (Prims.uu___is_Cons
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_6d68efba385d9e1b939b5b0953db83c7_2))
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              (Prims.__proj__Cons__item__tl
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_6d68efba385d9e1b939b5b0953db83c7_2)))))
          ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(69,2-71,44)
          (not
           ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(69,2-71,44)
           (and
            (BoxBool_proj_0
             (Prims.uu___is_Cons
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_6d68efba385d9e1b939b5b0953db83c7_2))
            (BoxBool_proj_0
             (Prims.uu___is_Cons
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              (Prims.__proj__Cons__item__tl
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_6d68efba385d9e1b939b5b0953db83c7_2))))))
         label_3)
        ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(69,2-71,44)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
            ;; def=FStar.OrdSet.fst(65,27-70,7); use=FStar.OrdSet.fst(69,8-70,7)
            (=
             x_6d68efba385d9e1b939b5b0953db83c7_2
             (Prims.Cons
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              @x1
              (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
           ;; def=FStar.OrdSet.fst(19,29-67,55); use=FStar.OrdSet.fst(70,11-70,13)
           (and
            ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(70,11-70,13)
            (or
             label_4
             ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(70,11-70,13)
             (BoxBool_proj_0
              (FStar.OrdSet.sorted
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_8ef5587a6264fd81b0d3cac747e5a773_1
               (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
            ;; def=FStar.OrdSet.fst(66,4-66,52); use=FStar.OrdSet.fst(70,11-70,13)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
               ;; def=FStar.OrdSet.fst(66,15-66,51); use=FStar.OrdSet.fst(70,11-70,13)
               (or
                label_5
                ;; def=FStar.OrdSet.fst(66,15-66,51); use=FStar.OrdSet.fst(70,11-70,13)
                (=
                 (FStar.OrdSet.mem
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_8ef5587a6264fd81b0d3cac747e5a773_1
                  @x2
                  (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                 (Prims.op_AmpAmp
                  (FStar.OrdSet.mem
                   x_9cd1733a5204f989dbb2f01d5984df93_0
                   x_8ef5587a6264fd81b0d3cac747e5a773_1
                   @x2
                   x_6d68efba385d9e1b939b5b0953db83c7_2)
                  (Prims.op_disEquality
                   x_9cd1733a5204f989dbb2f01d5984df93_0
                   @x2
                   (FStar.OrdSet.last
                    x_9cd1733a5204f989dbb2f01d5984df93_0
                    x_8ef5587a6264fd81b0d3cac747e5a773_1
                    x_6d68efba385d9e1b939b5b0953db83c7_2))))))
              :qid @query.9))
            (let
              ((@lb2
                (Prims.op_disEquality
                 (FStar.OrdSet.ordset
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_8ef5587a6264fd81b0d3cac747e5a773_1)
                 (FStar.OrdSet.tail
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_8ef5587a6264fd81b0d3cac747e5a773_1
                  x_6d68efba385d9e1b939b5b0953db83c7_2)
                 (FStar.OrdSet.empty
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_8ef5587a6264fd81b0d3cac747e5a773_1))))
             (implies
              (= @lb2 (BoxBool true))
              ;; def=FStar.OrdSet.fst(67,29-67,44); use=FStar.OrdSet.fst(70,11-70,13)
              (or
               label_6
               ;; def=FStar.OrdSet.fst(67,29-67,44); use=FStar.OrdSet.fst(70,11-70,13)
               (=
                (FStar.OrdSet.head
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_8ef5587a6264fd81b0d3cac747e5a773_1
                 x_6d68efba385d9e1b939b5b0953db83c7_2)
                (FStar.OrdSet.head
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_8ef5587a6264fd81b0d3cac747e5a773_1
                 (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))))))
          :qid @query.8))
        (implies
         ;; def=Prims.fst(355,19-355,21); use=FStar.OrdSet.fst(69,2-71,44)
         (not
          ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(69,2-71,44)
          (and
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_6d68efba385d9e1b939b5b0953db83c7_2))
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             (Prims.__proj__Cons__item__tl
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_6d68efba385d9e1b939b5b0953db83c7_2)))))
         ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(69,2-71,44)
         (forall ((@x1 Term))
          (! (implies
            (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
            ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(69,2-71,44)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
               ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(69,2-71,44)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                   ;; def=FStar.OrdSet.fst(65,27-71,11); use=FStar.OrdSet.fst(69,8-71,11)
                   (=
                    x_6d68efba385d9e1b939b5b0953db83c7_2
                    (Prims.Cons
                     U_zero
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     @x1
                     (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3))))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(69,2-71,44)
                  (and
                   ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(71,37-71,43)
                   (or
                    label_7
                    ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(71,37-71,43)
                    (BoxBool_proj_0
                     (FStar.OrdSet.sorted
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_8ef5587a6264fd81b0d3cac747e5a773_1
                      (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3))))
                   ;; def=FStar.OrdSet.fst(65,41-65,51); use=FStar.OrdSet.fst(71,37-71,43)
                   (or
                    label_8
                    ;; def=FStar.OrdSet.fst(65,41-65,51); use=FStar.OrdSet.fst(71,37-71,43)
                    (not
                     (=
                      (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3)
                      (FStar.OrdSet.empty
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_8ef5587a6264fd81b0d3cac747e5a773_1))))
                   ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(71,37-71,43)
                   (or
                    label_9
                    ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(71,37-71,43)
                    (Valid
                     ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(71,37-71,43)
                     (Prims.precedes
                      (U_succ U_zero)
                      (U_succ U_zero)
                      Prims.eqtype
                      Prims.eqtype
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_9cd1733a5204f989dbb2f01d5984df93_0))
                    ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(71,37-71,43)
                    (Valid
                     ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(71,37-71,43)
                     (Prims.precedes
                      U_zero
                      U_zero
                      (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
                      (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
                      x_8ef5587a6264fd81b0d3cac747e5a773_1
                      x_8ef5587a6264fd81b0d3cac747e5a773_1))
                    ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(71,37-71,43)
                    (Valid
                     ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(71,37-71,43)
                     (Prims.precedes
                      U_zero
                      U_zero
                      (FStar.OrdSet.ordset
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_8ef5587a6264fd81b0d3cac747e5a773_1)
                      (FStar.OrdSet.ordset
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_8ef5587a6264fd81b0d3cac747e5a773_1)
                      (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3)
                      x_6d68efba385d9e1b939b5b0953db83c7_2)))
                   ;; def=Prims.fst(322,2-322,58); use=FStar.OrdSet.fst(69,2-71,44)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Tm_refine_173c1a00d12814f17012e802dd6236f9)
                       ;; def=Prims.fst(322,26-322,41); use=FStar.OrdSet.fst(69,2-71,44)
                       (= @x4 (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3)))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(69,2-71,44)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 (Tm_refine_0c654ec94fb04a4b31f11fe5792a5116 @x2 @x3))
                          ;; def=FStar.OrdSet.fst(65,56-71,44); use=FStar.OrdSet.fst(71,18-71,44)
                          (=
                           (FStar.OrdSet.liat_direct
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            x_8ef5587a6264fd81b0d3cac747e5a773_1
                            (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3))
                           @x5))
                         ;; def=Prims.fst(322,2-322,58); use=FStar.OrdSet.fst(69,2-71,44)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 (Tm_refine_0c654ec94fb04a4b31f11fe5792a5116 @x2 @x3))
                             ;; def=Prims.fst(322,26-322,41); use=FStar.OrdSet.fst(69,2-71,44)
                             (=
                              @x6
                              (FStar.OrdSet.liat_direct
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               x_8ef5587a6264fd81b0d3cac747e5a773_1
                               (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3)))
                             ;; def=Prims.fst(578,20-578,22); use=FStar.OrdSet.fst(69,2-71,44)
                             (=
                              (FStar.OrdSet.liat_direct
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               x_8ef5587a6264fd81b0d3cac747e5a773_1
                               (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3))
                              @x6))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(69,2-71,44)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x7
                                 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                                ;; def=FStar.OrdSet.fst(65,56-71,44); use=FStar.OrdSet.fst(69,2-71,44)
                                (=
                                 (Prims.Cons
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  @x1
                                  (FStar.OrdSet.liat_direct
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_8ef5587a6264fd81b0d3cac747e5a773_1
                                   (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3)))
                                 @x7))
                               ;; def=FStar.OrdSet.fst(19,29-67,55); use=FStar.OrdSet.fst(71,15-71,44)
                               (and
                                ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(71,15-71,44)
                                (or
                                 label_10
                                 ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(71,15-71,44)
                                 (BoxBool_proj_0
                                  (FStar.OrdSet.sorted
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_8ef5587a6264fd81b0d3cac747e5a773_1
                                   (Prims.Cons
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    @x1
                                    (FStar.OrdSet.liat_direct
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_8ef5587a6264fd81b0d3cac747e5a773_1
                                     (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3))))))
                                ;; def=FStar.OrdSet.fst(66,4-66,52); use=FStar.OrdSet.fst(71,15-71,44)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (HasType @x8 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                   ;; def=FStar.OrdSet.fst(66,15-66,51); use=FStar.OrdSet.fst(71,15-71,44)
                                   (or
                                    label_11
                                    ;; def=FStar.OrdSet.fst(66,15-66,51); use=FStar.OrdSet.fst(71,15-71,44)
                                    (=
                                     (FStar.OrdSet.mem
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      x_8ef5587a6264fd81b0d3cac747e5a773_1
                                      @x8
                                      (Prims.Cons
                                       U_zero
                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                       @x1
                                       (FStar.OrdSet.liat_direct
                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                        x_8ef5587a6264fd81b0d3cac747e5a773_1
                                        (Prims.Cons
                                         U_zero
                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                         @x2
                                         @x3))))
                                     (Prims.op_AmpAmp
                                      (FStar.OrdSet.mem
                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                       x_8ef5587a6264fd81b0d3cac747e5a773_1
                                       @x8
                                       x_6d68efba385d9e1b939b5b0953db83c7_2)
                                      (Prims.op_disEquality
                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                       @x8
                                       (FStar.OrdSet.last
                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                        x_8ef5587a6264fd81b0d3cac747e5a773_1
                                        x_6d68efba385d9e1b939b5b0953db83c7_2))))))
                                  :qid @query.17))
                                (let
                                  ((@lb8
                                    (Prims.op_disEquality
                                     (FStar.OrdSet.ordset
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      x_8ef5587a6264fd81b0d3cac747e5a773_1)
                                     (FStar.OrdSet.tail
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      x_8ef5587a6264fd81b0d3cac747e5a773_1
                                      x_6d68efba385d9e1b939b5b0953db83c7_2)
                                     (FStar.OrdSet.empty
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      x_8ef5587a6264fd81b0d3cac747e5a773_1))))
                                 (implies
                                  (= @lb8 (BoxBool true))
                                  ;; def=FStar.OrdSet.fst(67,29-67,44); use=FStar.OrdSet.fst(71,15-71,44)
                                  (or
                                   label_12
                                   ;; def=FStar.OrdSet.fst(67,29-67,44); use=FStar.OrdSet.fst(71,15-71,44)
                                   (=
                                    (FStar.OrdSet.head
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_8ef5587a6264fd81b0d3cac747e5a773_1
                                     x_6d68efba385d9e1b939b5b0953db83c7_2)
                                    (FStar.OrdSet.head
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_8ef5587a6264fd81b0d3cac747e5a773_1
                                     (Prims.Cons
                                      U_zero
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      @x1
                                      (FStar.OrdSet.liat_direct
                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                       x_8ef5587a6264fd81b0d3cac747e5a773_1
                                       (Prims.Cons
                                        U_zero
                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                        @x2
                                        @x3))))))))))
                              :qid @query.16)))
                           :qid @query.15)))
                        :qid @query.14)))
                     :qid @query.13))))
                 :qid @query.12)))
              :qid @query.11)))
           :qid @query.10)))))
      :qid @query.6))))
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

; QUERY ID: (FStar.OrdSet.liat_direct, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_8abfc346d041ab51c8012240bdc0d23c (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(65,21-71,44)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_8abfc346d041ab51c8012240bdc0d23c @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_8abfc346d041ab51c8012240bdc0d23c @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8abfc346d041ab51c8012240bdc0d23c))
  :named refinement_kinding_Tm_refine_8abfc346d041ab51c8012240bdc0d23c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(65,21-71,44)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8abfc346d041ab51c8012240bdc0d23c @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.OrdSet.ordset @x2 @x3))
      ;; def=FStar.OrdSet.fst(65,41-65,51); use=FStar.OrdSet.fst(65,41-65,51)
      (not (= @x1 (FStar.OrdSet.empty @x2 @x3)))
      ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(65,21-71,44)
      ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(65,21-71,44)
      (or
       ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(69,2-71,44)
       (Valid
        ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(69,2-71,44)
        (Prims.precedes (U_succ U_zero) (U_succ U_zero) Prims.eqtype Prims.eqtype @x2 @x4))
       ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(65,21-71,44)
       (and
        ;; def=FStar.OrdSet.fst(65,21-65,22); use=FStar.OrdSet.fst(65,21-65,22)
        (Valid
         ;; def=FStar.OrdSet.fst(65,21-65,22); use=FStar.OrdSet.fst(65,21-65,22)
         (Prims.op_Equals_Equals_Equals (U_succ U_zero) Prims.eqtype Prims.eqtype @x2 @x4))
        ;; def=FStar.OrdSet.fst(65,24-71,44); use=FStar.OrdSet.fst(65,24-71,44)
        (or
         ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(69,2-71,44)
         (Valid
          ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(69,2-71,44)
          (Prims.precedes U_zero U_zero (FStar.OrdSet.cmp @x2) (FStar.OrdSet.cmp @x4) @x3 @x5))
         ;; def=FStar.OrdSet.fst(65,24-71,44); use=FStar.OrdSet.fst(65,24-71,44)
         (and
          ;; def=FStar.OrdSet.fst(65,24-65,25); use=FStar.OrdSet.fst(65,24-65,25)
          (Valid
           ;; def=FStar.OrdSet.fst(65,24-65,25); use=FStar.OrdSet.fst(65,24-65,25)
           (Prims.op_Equals_Equals_Equals
            U_zero
            (FStar.OrdSet.cmp @x2)
            (FStar.OrdSet.cmp @x4)
            @x3
            @x5))
          ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(69,2-71,44)
          (Valid
           ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(69,2-71,44)
           (Prims.precedes
            U_zero
            U_zero
            (FStar.OrdSet.ordset @x2 @x3)
            (FStar.OrdSet.ordset @x4 @x5)
            @x1
            @x6))))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_8abfc346d041ab51c8012240bdc0d23c @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_8abfc346d041ab51c8012240bdc0d23c))
  :named refinement_interpretation_Tm_refine_8abfc346d041ab51c8012240bdc0d23c))
; haseq for Tm_refine_8abfc346d041ab51c8012240bdc0d23c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(65,21-71,44)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8abfc346d041ab51c8012240bdc0d23c @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_8abfc346d041ab51c8012240bdc0d23c @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_8abfc346d041ab51c8012240bdc0d23c))
  :named haseqTm_refine_8abfc346d041ab51c8012240bdc0d23c))


; Encoding query formula : (forall (a: Prims.eqtype) (f: FStar.OrdSet.cmp a).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     forall (s: FStar.OrdSet.ordset a f).
;       (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;       Prims.hasEq (FStar.OrdSet.ordset a f)) /\
; (forall (a: Prims.eqtype)
;     (f: FStar.OrdSet.cmp a)
;     (s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty}).
;     (forall (a: Prims.eqtype) (f: FStar.OrdSet.cmp a).
;         (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;         forall (s: FStar.OrdSet.ordset a f).
;           (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;           Prims.hasEq (FStar.OrdSet.ordset a f)) /\
;     (forall (a: Prims.eqtype)
;         (f: FStar.OrdSet.cmp a)
;         (s:
;         (s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty})
;           {a << a \/ a === a /\ (f << f \/ f === f /\ s << s)}).
;         (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;         forall (l: FStar.OrdSet.ordset a f).
;           (forall (x: a).
;               FStar.OrdSet.mem x s ==>
;               s <> FStar.OrdSet.empty /\ (a << a \/ a === a /\ (f << f \/ f === f /\ s << s)) ==>
;               s <> FStar.OrdSet.empty) /\
;           ((forall (x: a). FStar.OrdSet.mem x l = (FStar.OrdSet.mem x s && x <> FStar.OrdSet.last s)
;             ) ==>
;             Prims.hasEq (FStar.OrdSet.ordset a f) /\
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.OrdSet.ordset a f ==>
;                 (s <> FStar.OrdSet.empty /\ (a << a \/ a === a /\ (f << f \/ f === f /\ s << s)) ==>
;                   s <> FStar.OrdSet.empty) /\
;                 (forall (any_result:
;                     s:
;                     (s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty})
;                       {a << a \/ a === a /\ (f << f \/ f === f /\ s << s)}).
;                     s == any_result ==>
;                     (forall (any_result: FStar.OrdSet.ordset a f).
;                         FStar.OrdSet.tail s == any_result ==>
;                         (forall (any_result: Prims.bool).
;                             FStar.OrdSet.tail s <> FStar.OrdSet.empty == any_result ==>
;                             (forall (k: Prims.pure_post Prims.prop).
;                                 (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;                                 FStar.OrdSet.tail s <> FStar.OrdSet.empty == true ==>
;                                 (s <> FStar.OrdSet.empty /\
;                                   (a << a \/ a === a /\ (f << f \/ f === f /\ s << s)) ==>
;                                   s <> FStar.OrdSet.empty) /\
;                                 (forall (any_result:
;                                     s:
;                                     (s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty})
;                                       {a << a \/ a === a /\ (f << f \/ f === f /\ s << s)}).
;                                     s == any_result ==>
;                                     (forall (any_result: a).
;                                         FStar.OrdSet.head s == any_result ==>
;                                         l <> FStar.OrdSet.empty))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec liat_direct’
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
   ;; def=FStar.OrdSet.fst(65,0-71,44); use=FStar.OrdSet.fst(65,0-71,44)
   (and
    ;; def=FStar.OrdSet.fst(65,0-71,44); use=FStar.OrdSet.fst(65,0-71,44)
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
       ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(69,2-71,44)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(65,41-65,42)
          (or
           label_1
           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(69,2-71,44)
           (Valid
            ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(69,2-71,44)
            (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
         :qid @query.1)))
      :qid @query))
    ;; def=FStar.OrdSet.fst(65,0-71,44); use=FStar.OrdSet.fst(65,0-71,44)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.eqtype)
        (HasType @x1 (FStar.OrdSet.cmp @x0))
        (HasType @x2 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1)))
       ;; def=FStar.OrdSet.fst(65,0-71,44); use=FStar.OrdSet.fst(65,0-71,44)
       (and
        ;; def=FStar.OrdSet.fst(65,0-71,44); use=FStar.OrdSet.fst(65,0-71,44)
        (forall ((@x3 Term) (@x4 Term))
         (! (implies
           (and (HasType @x3 Prims.eqtype) (HasType @x4 (FStar.OrdSet.cmp @x3)))
           ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(65,21-71,44)
           (forall ((@x5 Term))
            (! (implies
              (HasType @x5 (FStar.OrdSet.ordset @x3 @x4))
              ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(65,41-65,42)
              (or
               label_2
               ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(65,41-65,42)
               (Valid
                ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(65,41-65,42)
                (Prims.hasEq U_zero (FStar.OrdSet.ordset @x3 @x4)))))
             :qid @query.4)))
          :qid @query.3))
        ;; def=FStar.OrdSet.fst(65,0-71,44); use=FStar.OrdSet.fst(65,0-71,44)
        (forall ((@x3 Term) (@x4 Term) (@x5 Term))
         (! (implies
           (and
            (HasType @x3 Prims.eqtype)
            (HasType @x4 (FStar.OrdSet.cmp @x3))
            (HasType @x5 (Tm_refine_8abfc346d041ab51c8012240bdc0d23c @x3 @x4 @x0 @x1 @x2)))
           ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(65,21-71,44)
           (forall ((@x6 Term))
            (! (implies
              (HasType @x6 (FStar.OrdSet.ordset @x3 @x4))
              ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(66,4-67,55)
              (and
               ;; def=FStar.OrdSet.fst(66,4-67,55); use=FStar.OrdSet.fst(66,4-67,55)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType @x7 @x3)
                   ;; def=FStar.OrdSet.fst(66,26-66,33); use=FStar.OrdSet.fst(66,26-66,33)
                   (BoxBool_proj_0 (FStar.OrdSet.mem @x3 @x4 @x7 @x5))
                   ;; def=FStar.OrdSet.fst(65,41-65,51); use=FStar.OrdSet.fst(66,48-66,49)
                   (not (= @x5 (FStar.OrdSet.empty @x3 @x4)))
                   ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(66,48-66,49)
                   ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(66,48-66,49)
                   (or
                    ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(66,48-66,49)
                    (Valid
                     ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(66,48-66,49)
                     (Prims.precedes
                      (U_succ U_zero)
                      (U_succ U_zero)
                      Prims.eqtype
                      Prims.eqtype
                      @x3
                      @x0))
                    ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(66,48-66,49)
                    (and
                     ;; def=FStar.OrdSet.fst(65,21-65,22); use=FStar.OrdSet.fst(66,48-66,49)
                     (Valid
                      ;; def=FStar.OrdSet.fst(65,21-65,22); use=FStar.OrdSet.fst(66,48-66,49)
                      (Prims.op_Equals_Equals_Equals
                       (U_succ U_zero)
                       Prims.eqtype
                       Prims.eqtype
                       @x3
                       @x0))
                     ;; def=FStar.OrdSet.fst(65,24-71,44); use=FStar.OrdSet.fst(66,48-66,49)
                     (or
                      ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(66,48-66,49)
                      (Valid
                       ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(66,48-66,49)
                       (Prims.precedes
                        U_zero
                        U_zero
                        (FStar.OrdSet.cmp @x3)
                        (FStar.OrdSet.cmp @x0)
                        @x4
                        @x1))
                      ;; def=FStar.OrdSet.fst(65,24-71,44); use=FStar.OrdSet.fst(66,48-66,49)
                      (and
                       ;; def=FStar.OrdSet.fst(65,24-65,25); use=FStar.OrdSet.fst(66,48-66,49)
                       (Valid
                        ;; def=FStar.OrdSet.fst(65,24-65,25); use=FStar.OrdSet.fst(66,48-66,49)
                        (Prims.op_Equals_Equals_Equals
                         U_zero
                         (FStar.OrdSet.cmp @x3)
                         (FStar.OrdSet.cmp @x0)
                         @x4
                         @x1))
                       ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(66,48-66,49)
                       (Valid
                        ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(66,48-66,49)
                        (Prims.precedes
                         U_zero
                         U_zero
                         (FStar.OrdSet.ordset @x3 @x4)
                         (FStar.OrdSet.ordset @x0 @x1)
                         @x5
                         @x2)))))))
                  ;; def=FStar.OrdSet.fsti(47,47-47,57); use=FStar.OrdSet.fst(66,48-66,49)
                  (or
                   label_3
                   ;; def=FStar.OrdSet.fsti(47,47-47,57); use=FStar.OrdSet.fst(66,48-66,49)
                   (not (= @x5 (FStar.OrdSet.empty @x3 @x4)))))
                 :qid @query.7))
               (implies
                ;; def=FStar.OrdSet.fst(66,4-66,52); use=FStar.OrdSet.fst(66,4-66,52)
                (forall ((@x7 Term))
                 (! (implies
                   (HasType @x7 @x3)
                   ;; def=FStar.OrdSet.fst(66,15-66,51); use=FStar.OrdSet.fst(66,15-66,51)
                   (=
                    (FStar.OrdSet.mem @x3 @x4 @x7 @x6)
                    (Prims.op_AmpAmp
                     (FStar.OrdSet.mem @x3 @x4 @x7 @x5)
                     (Prims.op_disEquality @x3 @x7 (FStar.OrdSet.last @x3 @x4 @x5)))))
                  :qid @query.8))
                ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(66,4-67,55)
                (and
                 ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(67,8-67,12)
                 (or
                  label_4
                  ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(67,8-67,12)
                  (Valid
                   ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(67,8-67,12)
                   (Prims.hasEq U_zero (FStar.OrdSet.ordset @x3 @x4))))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.OrdSet.fst(66,4-67,55)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 Prims.eqtype)
                     ;; def=Prims.fst(322,26-322,41); use=FStar.OrdSet.fst(66,4-67,55)
                     (= @x7 (FStar.OrdSet.ordset @x3 @x4)))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(66,4-67,55)
                    (and
                     (implies
                      ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(67,13-67,14)
                      (and
                       ;; def=FStar.OrdSet.fst(65,41-65,51); use=FStar.OrdSet.fst(67,13-67,14)
                       (not (= @x5 (FStar.OrdSet.empty @x3 @x4)))
                       ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(67,13-67,14)
                       ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(67,13-67,14)
                       (or
                        ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(67,13-67,14)
                        (Valid
                         ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(67,13-67,14)
                         (Prims.precedes
                          (U_succ U_zero)
                          (U_succ U_zero)
                          Prims.eqtype
                          Prims.eqtype
                          @x3
                          @x0))
                        ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(67,13-67,14)
                        (and
                         ;; def=FStar.OrdSet.fst(65,21-65,22); use=FStar.OrdSet.fst(67,13-67,14)
                         (Valid
                          ;; def=FStar.OrdSet.fst(65,21-65,22); use=FStar.OrdSet.fst(67,13-67,14)
                          (Prims.op_Equals_Equals_Equals
                           (U_succ U_zero)
                           Prims.eqtype
                           Prims.eqtype
                           @x3
                           @x0))
                         ;; def=FStar.OrdSet.fst(65,24-71,44); use=FStar.OrdSet.fst(67,13-67,14)
                         (or
                          ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(67,13-67,14)
                          (Valid
                           ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(67,13-67,14)
                           (Prims.precedes
                            U_zero
                            U_zero
                            (FStar.OrdSet.cmp @x3)
                            (FStar.OrdSet.cmp @x0)
                            @x4
                            @x1))
                          ;; def=FStar.OrdSet.fst(65,24-71,44); use=FStar.OrdSet.fst(67,13-67,14)
                          (and
                           ;; def=FStar.OrdSet.fst(65,24-65,25); use=FStar.OrdSet.fst(67,13-67,14)
                           (Valid
                            ;; def=FStar.OrdSet.fst(65,24-65,25); use=FStar.OrdSet.fst(67,13-67,14)
                            (Prims.op_Equals_Equals_Equals
                             U_zero
                             (FStar.OrdSet.cmp @x3)
                             (FStar.OrdSet.cmp @x0)
                             @x4
                             @x1))
                           ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(67,13-67,14)
                           (Valid
                            ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(67,13-67,14)
                            (Prims.precedes
                             U_zero
                             U_zero
                             (FStar.OrdSet.ordset @x3 @x4)
                             (FStar.OrdSet.ordset @x0 @x1)
                             @x5
                             @x2)))))))
                      ;; def=FStar.OrdSet.fsti(39,46-39,54); use=FStar.OrdSet.fst(67,13-67,14)
                      (or
                       label_5
                       ;; def=FStar.OrdSet.fsti(39,46-39,54); use=FStar.OrdSet.fst(67,13-67,14)
                       (not (= @x5 (FStar.OrdSet.empty @x3 @x4)))))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(66,4-67,55)
                     (forall ((@x8 Term))
                      (! (implies
                        (and
                         (HasType
                          @x8
                          (Tm_refine_8abfc346d041ab51c8012240bdc0d23c @x3 @x4 @x0 @x1 @x2))
                         ;; def=FStar.OrdSet.fsti(39,33-39,34); use=FStar.OrdSet.fst(66,4-67,55)
                         (= @x5 @x8))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(66,4-67,55)
                        (forall ((@x9 Term))
                         (! (implies
                           (and
                            (HasType @x9 (FStar.OrdSet.ordset @x3 @x4))
                            ;; def=FStar.OrdSet.fst(66,4-67,55); use=FStar.OrdSet.fst(66,4-67,55)
                            (= (FStar.OrdSet.tail @x3 @x4 @x5) @x9))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(66,4-67,55)
                           (forall ((@x10 Term))
                            (! (implies
                              (and
                               (HasType @x10 Prims.bool)
                               ;; def=FStar.OrdSet.fst(67,8-67,23); use=FStar.OrdSet.fst(67,8-67,23)
                               (=
                                (Prims.op_disEquality
                                 (FStar.OrdSet.ordset @x3 @x4)
                                 (FStar.OrdSet.tail @x3 @x4 @x5)
                                 (FStar.OrdSet.empty @x3 @x4))
                                @x10))
                              ;; def=FStar.OrdSet.fst(65,56-68,4); use=FStar.OrdSet.fst(65,56-68,4)
                              (forall ((@x11 Term))
                               (! (implies
                                 (and
                                  (HasType @x11 (Prims.pure_post U_zero Prims.prop))
                                  ;; def=Prims.fst(368,29-368,90); use=FStar.OrdSet.fst(66,4-67,55)
                                  (forall ((@x12 Term))
                                   (! ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(66,4-67,55)
                                    (Valid
                                     ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(66,4-67,55)
                                     (ApplyTT @x11 @x12))
                                    :pattern ((ApplyTT @x11 @x12))
                                    :qid @query.14))
                                  ;; def=FStar.OrdSet.fst(67,8-67,23); use=FStar.OrdSet.fst(67,8-67,23)
                                  (=
                                   (Prims.op_disEquality
                                    (FStar.OrdSet.ordset @x3 @x4)
                                    (FStar.OrdSet.tail @x3 @x4 @x5)
                                    (FStar.OrdSet.empty @x3 @x4))
                                   (BoxBool true)))
                                 ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(66,4-67,55)
                                 (and
                                  (implies
                                   ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(67,34-67,35)
                                   (and
                                    ;; def=FStar.OrdSet.fst(65,41-65,51); use=FStar.OrdSet.fst(67,34-67,35)
                                    (not (= @x5 (FStar.OrdSet.empty @x3 @x4)))
                                    ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(67,34-67,35)
                                    ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(67,34-67,35)
                                    (or
                                     ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(67,34-67,35)
                                     (Valid
                                      ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(67,34-67,35)
                                      (Prims.precedes
                                       (U_succ U_zero)
                                       (U_succ U_zero)
                                       Prims.eqtype
                                       Prims.eqtype
                                       @x3
                                       @x0))
                                     ;; def=FStar.OrdSet.fst(65,21-71,44); use=FStar.OrdSet.fst(67,34-67,35)
                                     (and
                                      ;; def=FStar.OrdSet.fst(65,21-65,22); use=FStar.OrdSet.fst(67,34-67,35)
                                      (Valid
                                       ;; def=FStar.OrdSet.fst(65,21-65,22); use=FStar.OrdSet.fst(67,34-67,35)
                                       (Prims.op_Equals_Equals_Equals
                                        (U_succ U_zero)
                                        Prims.eqtype
                                        Prims.eqtype
                                        @x3
                                        @x0))
                                      ;; def=FStar.OrdSet.fst(65,24-71,44); use=FStar.OrdSet.fst(67,34-67,35)
                                      (or
                                       ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(67,34-67,35)
                                       (Valid
                                        ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(67,34-67,35)
                                        (Prims.precedes
                                         U_zero
                                         U_zero
                                         (FStar.OrdSet.cmp @x3)
                                         (FStar.OrdSet.cmp @x0)
                                         @x4
                                         @x1))
                                       ;; def=FStar.OrdSet.fst(65,24-71,44); use=FStar.OrdSet.fst(67,34-67,35)
                                       (and
                                        ;; def=FStar.OrdSet.fst(65,24-65,25); use=FStar.OrdSet.fst(67,34-67,35)
                                        (Valid
                                         ;; def=FStar.OrdSet.fst(65,24-65,25); use=FStar.OrdSet.fst(67,34-67,35)
                                         (Prims.op_Equals_Equals_Equals
                                          U_zero
                                          (FStar.OrdSet.cmp @x3)
                                          (FStar.OrdSet.cmp @x0)
                                          @x4
                                          @x1))
                                        ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(67,34-67,35)
                                        (Valid
                                         ;; def=FStar.OrdSet.fst(69,2-71,44); use=FStar.OrdSet.fst(67,34-67,35)
                                         (Prims.precedes
                                          U_zero
                                          U_zero
                                          (FStar.OrdSet.ordset @x3 @x4)
                                          (FStar.OrdSet.ordset @x0 @x1)
                                          @x5
                                          @x2)))))))
                                   ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(67,34-67,35)
                                   (or
                                    label_6
                                    ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(67,34-67,35)
                                    (not (= @x5 (FStar.OrdSet.empty @x3 @x4)))))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(66,4-67,55)
                                  (forall ((@x12 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x12
                                       (Tm_refine_8abfc346d041ab51c8012240bdc0d23c
                                        @x3
                                        @x4
                                        @x0
                                        @x1
                                        @x2))
                                      ;; def=FStar.OrdSet.fsti(40,33-40,34); use=FStar.OrdSet.fst(66,4-67,55)
                                      (= @x5 @x12))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(66,4-67,55)
                                     (forall ((@x13 Term))
                                      (! (implies
                                        (and
                                         (HasType @x13 @x3)
                                         ;; def=FStar.OrdSet.fst(66,4-67,55); use=FStar.OrdSet.fst(66,4-67,55)
                                         (= (FStar.OrdSet.head @x3 @x4 @x5) @x13))
                                        ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(67,43-67,44)
                                        (or
                                         label_7
                                         ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(67,43-67,44)
                                         (not (= @x6 (FStar.OrdSet.empty @x3 @x4)))))
                                       :qid @query.16)))
                                    :qid @query.15))))
                                :qid @query.13)))
                             :qid @query.12)))
                          :qid @query.11)))
                       :qid @query.10))))
                   :qid @query.9))))))
             :qid @query.6)))
          :qid @query.5))))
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

; QUERY ID: (FStar.OrdSet.liat_direct, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.OrdSet.cmp a)
;   (s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty}).
;   (* - Could not prove post-condition *)
;   FStar.OrdSet.sorted f s /\ s <> FStar.OrdSet.empty ==> FStar.List.Tot.Base.length s > 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘let liat_lib’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.OrdSet.cmp @x0))
       (HasType @x2 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1))
       ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(73,75-73,76)
       (BoxBool_proj_0 (FStar.OrdSet.sorted @x0 @x1 @x2))
       ;; def=FStar.OrdSet.fst(73,34-73,44); use=FStar.OrdSet.fst(73,75-73,76)
       (not (= @x2 (FStar.OrdSet.empty @x0 @x1))))
      ;; def=FStar.List.Tot.Base.fst(482,32-482,44); use=FStar.OrdSet.fst(73,75-73,76)
      (or
       label_1
       ;; def=FStar.List.Tot.Base.fst(482,32-482,44); use=FStar.OrdSet.fst(73,75-73,76)
       (> (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x0 @x2)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.OrdSet.liat_lib, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype) (f: FStar.OrdSet.cmp a).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (s: FStar.OrdSet.ordset a f).
;     (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;     Prims.hasEq (FStar.OrdSet.ordset a f)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let liat_lib’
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
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
      ;; def=FStar.OrdSet.fst(73,49-73,77); use=FStar.OrdSet.fst(73,49-73,77)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
         ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(73,34-73,35)
         (or
          label_1
          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(73,49-73,77)
          (Valid
           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(73,49-73,77)
           (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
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

; QUERY ID: (FStar.OrdSet.liat_lib, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.OrdSet.liat_direct (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.OrdSet.liat_direct.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.OrdSet.liat_lib (Term Term Term) Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___1
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Pervasives.Native.fst (Universe Universe Term Term Term) Term)
(declare-fun Tm_refine_4120e8e24add6e16b0b8fe648f1688be (Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.OrdSet.liat_direct; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(65,8-65,19); use=FStar.OrdSet.fst(65,8-65,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.OrdSet.liat_direct @x0 @x1 @x2)
     (FStar.OrdSet.liat_direct.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.OrdSet.liat_direct @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.OrdSet.liat_direct.fuel_instrumented))
  :named @fuel_correspondence_FStar.OrdSet.liat_direct.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.OrdSet.liat_direct; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(65,8-65,19); use=FStar.OrdSet.fst(65,8-65,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.OrdSet.liat_direct.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.OrdSet.liat_direct.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.OrdSet.liat_direct.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.OrdSet.liat_direct.fuel_instrumented))
  :named @fuel_irrelevance_FStar.OrdSet.liat_direct.fuel_instrumented))
; Equation for FStar.OrdSet.liat_lib
;;; Fact-ids: Name FStar.OrdSet.liat_lib; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(73,4-73,12); use=FStar.OrdSet.fst(73,4-73,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.OrdSet.liat_lib @x0 @x1 @x2)
     (FStar.Pervasives.Native.fst
      U_zero
      U_zero
      (Prims.list U_zero @x0)
      @x0
      (FStar.List.Tot.Base.unsnoc U_zero @x0 @x2)))
    :pattern ((FStar.OrdSet.liat_lib @x0 @x1 @x2))
    :qid equation_FStar.OrdSet.liat_lib))
  :named equation_FStar.OrdSet.liat_lib))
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
; Equation for fuel-instrumented recursive function: FStar.OrdSet.liat_direct
;;; Fact-ids: Name FStar.OrdSet.liat_direct; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(65,8-65,19); use=FStar.OrdSet.fst(65,8-65,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (FStar.OrdSet.cmp @x1))
      (HasType @x3 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x1 @x2)))
     (=
      (FStar.OrdSet.liat_direct.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (and (is-Prims.Cons @lb4) (is-Prims.Nil (Prims.Cons_@tl @lb4)))
        (Prims.Nil U_zero @x1)
        (ite
         (and (is-Prims.Cons @lb4) (is-Prims.Cons (Prims.Cons_@tl @lb4)))
         (Prims.Cons
          U_zero
          @x1
          (Prims.Cons_@hd @lb4)
          (FStar.OrdSet.liat_direct.fuel_instrumented
           @u0
           @x1
           @x2
           (Prims.Cons
            U_zero
            @x1
            (Prims.Cons_@hd (Prims.Cons_@tl @lb4))
            (Prims.Cons_@tl (Prims.Cons_@tl @lb4)))))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.OrdSet.liat_direct.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.OrdSet.liat_direct.fuel_instrumented))
  :named equation_with_fuel_FStar.OrdSet.liat_direct.fuel_instrumented))
; haseq for Tm_refine_4120e8e24add6e16b0b8fe648f1688be
;;; Fact-ids: Name FStar.OrdSet.liat_direct; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(65,56-68,4); use=FStar.OrdSet.fst(65,56-68,4)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4120e8e24add6e16b0b8fe648f1688be @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4120e8e24add6e16b0b8fe648f1688be @x0 @x1 @x2))))
    :qid haseqTm_refine_4120e8e24add6e16b0b8fe648f1688be))
  :named haseqTm_refine_4120e8e24add6e16b0b8fe648f1688be))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.OrdSet.liat_direct; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(65,56-68,4); use=FStar.OrdSet.fst(65,56-68,4)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4120e8e24add6e16b0b8fe648f1688be @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.OrdSet.ordset @x2 @x3))
      ;; def=FStar.OrdSet.fst(66,4-66,52); use=FStar.OrdSet.fst(66,4-66,52)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x2)
         ;; def=FStar.OrdSet.fst(66,15-66,51); use=FStar.OrdSet.fst(66,15-66,51)
         (=
          (FStar.OrdSet.mem @x2 @x3 @x5 @x1)
          (Prims.op_AmpAmp
           (FStar.OrdSet.mem @x2 @x3 @x5 @x4)
           (Prims.op_disEquality @x2 @x5 (FStar.OrdSet.last @x2 @x3 @x4)))))
        :qid refinement_interpretation_Tm_refine_4120e8e24add6e16b0b8fe648f1688be.1))
      (let
        ((@lb5
          (Prims.op_disEquality
           (FStar.OrdSet.ordset @x2 @x3)
           (FStar.OrdSet.tail @x2 @x3 @x4)
           (FStar.OrdSet.empty @x2 @x3))))
       (implies
        (= @lb5 (BoxBool true))
        ;; def=FStar.OrdSet.fst(67,29-67,44); use=FStar.OrdSet.fst(67,29-67,44)
        (= (FStar.OrdSet.head @x2 @x3 @x4) (FStar.OrdSet.head @x2 @x3 @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4120e8e24add6e16b0b8fe648f1688be @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_4120e8e24add6e16b0b8fe648f1688be))
  :named refinement_interpretation_Tm_refine_4120e8e24add6e16b0b8fe648f1688be))
; refinement kinding
;;; Fact-ids: Name FStar.OrdSet.liat_direct; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(65,56-68,4); use=FStar.OrdSet.fst(65,56-68,4)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4120e8e24add6e16b0b8fe648f1688be @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4120e8e24add6e16b0b8fe648f1688be @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4120e8e24add6e16b0b8fe648f1688be))
  :named refinement_kinding_Tm_refine_4120e8e24add6e16b0b8fe648f1688be))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.OrdSet.liat_direct; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(65,8-65,19); use=FStar.OrdSet.fst(65,8-65,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (FStar.OrdSet.cmp @x1))
      (HasType @x3 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x1 @x2)))
     (HasType
      (FStar.OrdSet.liat_direct.fuel_instrumented @u0 @x1 @x2 @x3)
      (Tm_refine_4120e8e24add6e16b0b8fe648f1688be @x1 @x2 @x3)))
    :pattern ((FStar.OrdSet.liat_direct.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.OrdSet.liat_direct.fuel_instrumented))
  :named token_correspondence_FStar.OrdSet.liat_direct.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.liat_direct; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(65,8-65,19); use=FStar.OrdSet.fst(65,8-65,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1)))
     (HasType
      (FStar.OrdSet.liat_direct @x0 @x1 @x2)
      (Tm_refine_4120e8e24add6e16b0b8fe648f1688be @x0 @x1 @x2)))
    :pattern ((FStar.OrdSet.liat_direct @x0 @x1 @x2))
    :qid typing_FStar.OrdSet.liat_direct))
  :named typing_FStar.OrdSet.liat_direct))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.liat_lib; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(73,4-73,12); use=FStar.OrdSet.fst(73,4-73,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1)))
     (HasType (FStar.OrdSet.liat_lib @x0 @x1 @x2) (Prims.list U_zero @x0)))
    :pattern ((FStar.OrdSet.liat_lib @x0 @x1 @x2))
    :qid typing_FStar.OrdSet.liat_lib))
  :named typing_FStar.OrdSet.liat_lib))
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
(push) ;; push{1
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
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
 (! ;; def=FStar.OrdSet.fst(76,4-76,38); use=FStar.OrdSet.fst(76,41-77,67)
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


; _: ordset a f -> prop
(declare-fun Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 (Term Term) Term)
; kinding_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(23,35-23,53); use=FStar.OrdSet.fst(76,41-77,67)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924))
  :named kinding_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(23,35-23,53); use=FStar.OrdSet.fst(76,41-77,67)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x2 @x3)))
    :qid FStar.OrdSet_pre_typing_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924))
  :named FStar.OrdSet_pre_typing_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924))
; interpretation_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(23,35-23,53); use=FStar.OrdSet.fst(76,41-77,67)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x1 @x2))
     (and
      ;; def=FStar.OrdSet.fst(23,35-23,53); use=FStar.OrdSet.fst(76,41-77,67)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.OrdSet.ordset @x1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.OrdSet_interpretation_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x1 @x2)))
    :qid FStar.OrdSet_interpretation_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924))
  :named FStar.OrdSet_interpretation_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924))
(declare-fun Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(24,36-24,60); use=FStar.OrdSet.fst(76,41-76,57)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))
  :named refinement_kinding_Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(24,36-24,60); use=FStar.OrdSet.fst(76,41-76,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.OrdSet.ordset @x2 @x3))
      ;; def=FStar.OrdSet.fst(24,51-24,58); use=FStar.OrdSet.fst(76,41-76,57)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))
  :named refinement_interpretation_Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))
; haseq for Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(24,36-24,60); use=FStar.OrdSet.fst(76,41-76,57)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1))))
    :qid haseqTm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))
  :named haseqTm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))

(declare-fun Tm_abs_b841398de4310a47ebb592973ed6b50f (Term Term) Term)
; typing_Tm_abs_b841398de4310a47ebb592973ed6b50f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(77,14-77,64); use=FStar.OrdSet.fst(77,14-77,64)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_b841398de4310a47ebb592973ed6b50f @x0 @x1)
     (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x0 @x1))
    :pattern ((Tm_abs_b841398de4310a47ebb592973ed6b50f @x0 @x1))
    :qid typing_Tm_abs_b841398de4310a47ebb592973ed6b50f))
  :named typing_Tm_abs_b841398de4310a47ebb592973ed6b50f))
; interpretation_Tm_abs_b841398de4310a47ebb592973ed6b50f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(77,14-77,64); use=FStar.OrdSet.fst(77,14-77,64)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_b841398de4310a47ebb592973ed6b50f @x1 @x2) @x0)
     (let ((@lb3 (Prims.op_disEquality (Prims.list U_zero @x1) @x0 (Prims.Nil U_zero @x1))))
      (ite
       (= @lb3 (BoxBool true))
       (Prims.b2t
        (Prims.op_Equality
         (Prims.list U_zero @x1)
         (FStar.OrdSet.liat_direct @x1 @x2 @x0)
         (FStar.OrdSet.liat_lib @x1 @x2 @x0)))
       Prims.l_True)))
    :pattern ((ApplyTT (Tm_abs_b841398de4310a47ebb592973ed6b50f @x1 @x2) @x0))
    :qid interpretation_Tm_abs_b841398de4310a47ebb592973ed6b50f))
  :named interpretation_Tm_abs_b841398de4310a47ebb592973ed6b50f))
; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.OrdSet.cmp a)
;   (s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *) Prims.hasEq (Prims.list a)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.OrdSet.liat_direct s = FStar.OrdSet.liat_lib s ==> p pure_result) ==>
;       (forall (p: FStar.OrdSet.ordset a f).
;           (* - Could not prove post-condition *)
;           Prims.hasEq (Prims.list a) /\
;           (forall (return_val: Prims.eqtype).
;               return_val == Prims.list a ==>
;               (forall (any_result: Prims.bool).
;                   p <> [] == any_result ==>
;                   (forall (k: Prims.pure_post Prims.prop).
;                       (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;                       p <> [] == true ==>
;                       Prims.hasEq (Prims.list a) /\
;                       (forall (return_val: Prims.eqtype).
;                           return_val == Prims.list a ==>
;                           p <> FStar.OrdSet.empty /\
;                           (forall (any_result: FStar.OrdSet.ordset a f).
;                               p == any_result ==>
;                               (forall (any_result:
;                                   l:
;                                   FStar.OrdSet.ordset a f
;                                     { (forall (x: a).
;                                           FStar.OrdSet.mem x l =
;                                           (FStar.OrdSet.mem x p && x <> FStar.OrdSet.last p)) /\
;                                       (match FStar.OrdSet.tail p <> FStar.OrdSet.empty with
;                                         | true -> FStar.OrdSet.head p = FStar.OrdSet.head l
;                                         | _ -> Prims.l_True) }).
;                                   FStar.OrdSet.liat_direct p == any_result ==>
;                                   (forall (return_val:
;                                       l:
;                                       FStar.OrdSet.ordset a f
;                                         { (forall (x: a).
;                                               FStar.OrdSet.mem x l =
;                                               (FStar.OrdSet.mem x p && x <> FStar.OrdSet.last p)) /\
;                                           (match FStar.OrdSet.tail p <> FStar.OrdSet.empty with
;                                             | true -> FStar.OrdSet.head p = FStar.OrdSet.head l
;                                             | _ -> Prims.l_True) }).
;                                       return_val == FStar.OrdSet.liat_direct p ==>
;                                       FStar.OrdSet.liat_direct p == return_val ==>
;                                       p <> FStar.OrdSet.empty)))))))) /\
;       (forall (any_result: (_: FStar.OrdSet.ordset a f -> Prims.prop)).
;           (fun p ->
;               (match p <> [] with
;                 | true -> FStar.OrdSet.liat_direct p = FStar.OrdSet.liat_lib p
;                 | _ -> Prims.l_True)
;               <:
;               Prims.prop) ==
;           any_result ==>
;           (forall (l: FStar.OrdSet.ordset a f {Cons? l}).
;               (match l.tl <> [] with
;                 | true -> FStar.OrdSet.liat_direct l.tl = FStar.OrdSet.liat_lib l.tl
;                 | _ -> Prims.l_True) ==>
;               (match l <> [] with
;                 | true -> FStar.OrdSet.liat_direct l = FStar.OrdSet.liat_lib l
;                 | _ -> Prims.l_True)) /\
;           (forall (pure_result: Prims.unit).
;               (match s <> [] with
;                 | true -> FStar.OrdSet.liat_direct s = FStar.OrdSet.liat_lib s
;                 | _ -> Prims.l_True) ==>
;               p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let liat_eq’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.OrdSet.cmp @x0))
       (HasType @x2 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.OrdSet.fst(76,41-77,67); use=FStar.OrdSet.fst(76,41-77,67)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(19,20-19,28)
          (or
           label_1
           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(76,41-77,67)
           (Valid
            ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(76,41-77,67)
            (Prims.hasEq U_zero (Prims.list U_zero @x0)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(76,41-77,67)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_2 (HasType @x4 Prims.unit))
               ;; def=FStar.OrdSet.fst(76,10-76,38); use=FStar.OrdSet.fst(76,41-77,67)
               (or
                label_3
                ;; def=FStar.OrdSet.fst(76,10-76,38); use=FStar.OrdSet.fst(76,41-77,67)
                (= (FStar.OrdSet.liat_direct @x0 @x1 @x2) (FStar.OrdSet.liat_lib @x0 @x1 @x2))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(76,41-77,67)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(76,41-77,67)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(76,41-77,67)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(76,41-77,67)
                (ApplyTT @x3 @x4)))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(76,41-77,67)
          (and
           ;; def=FStar.OrdSet.fst(76,41-77,67); use=FStar.OrdSet.fst(76,41-77,67)
           (forall ((@x4 Term))
            (! (implies
              (HasType @x4 (FStar.OrdSet.ordset @x0 @x1))
              ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(77,14-77,64)
              (and
               ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(19,20-19,28)
               (or
                label_4
                ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(77,14-77,64)
                (Valid
                 ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(77,14-77,64)
                 (Prims.hasEq U_zero (Prims.list U_zero @x0))))
               ;; def=Prims.fst(322,2-322,58); use=FStar.OrdSet.fst(77,14-77,64)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Prims.eqtype)
                   ;; def=Prims.fst(322,26-322,41); use=FStar.OrdSet.fst(77,14-77,64)
                   (= @x5 (Prims.list U_zero @x0)))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(77,14-77,64)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.bool)
                      ;; def=FStar.OrdSet.fst(77,17-77,22); use=FStar.OrdSet.fst(77,17-77,22)
                      (=
                       (Prims.op_disEquality (Prims.list U_zero @x0) @x4 (Prims.Nil U_zero @x0))
                       @x6))
                     ;; def=FStar.OrdSet.fst(76,41-77,67); use=FStar.OrdSet.fst(76,41-77,67)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 (Prims.pure_post U_zero Prims.prop))
                         ;; def=Prims.fst(368,29-368,90); use=FStar.OrdSet.fst(77,14-77,64)
                         (forall ((@x8 Term))
                          (! ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(77,14-77,64)
                           (Valid
                            ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(77,14-77,64)
                            (ApplyTT @x7 @x8))
                           :pattern ((ApplyTT @x7 @x8))
                           :qid @query.8))
                         ;; def=FStar.OrdSet.fst(77,17-77,22); use=FStar.OrdSet.fst(77,17-77,22)
                         (=
                          (Prims.op_disEquality (Prims.list U_zero @x0) @x4 (Prims.Nil U_zero @x0))
                          (BoxBool true)))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(77,14-77,64)
                        (and
                         ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(19,20-19,28)
                         (or
                          label_5
                          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(77,14-77,64)
                          (Valid
                           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(77,14-77,64)
                           (Prims.hasEq U_zero (Prims.list U_zero @x0))))
                         ;; def=Prims.fst(322,2-322,58); use=FStar.OrdSet.fst(77,14-77,64)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType @x8 Prims.eqtype)
                             ;; def=Prims.fst(322,26-322,41); use=FStar.OrdSet.fst(77,14-77,64)
                             (= @x8 (Prims.list U_zero @x0)))
                            ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(77,14-77,64)
                            (and
                             ;; def=FStar.OrdSet.fst(65,41-65,51); use=FStar.OrdSet.fst(77,40-77,41)
                             (or
                              label_6
                              ;; def=FStar.OrdSet.fst(65,41-65,51); use=FStar.OrdSet.fst(77,40-77,41)
                              (not (= @x4 (FStar.OrdSet.empty @x0 @x1))))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(77,14-77,64)
                             (forall ((@x9 Term))
                              (! (implies
                                (and
                                 (HasType @x9 (FStar.OrdSet.ordset @x0 @x1))
                                 ;; def=FStar.OrdSet.fst(65,27-77,10); use=FStar.OrdSet.fst(77,14-77,64)
                                 (= @x4 @x9))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(77,14-77,64)
                                (forall ((@x10 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x10
                                     (Tm_refine_4120e8e24add6e16b0b8fe648f1688be @x0 @x1 @x4))
                                    ;; def=FStar.OrdSet.fst(65,56-77,41); use=FStar.OrdSet.fst(77,28-77,41)
                                    (= (FStar.OrdSet.liat_direct @x0 @x1 @x4) @x10))
                                   ;; def=Prims.fst(322,2-322,58); use=FStar.OrdSet.fst(77,14-77,64)
                                   (forall ((@x11 Term))
                                    (! (implies
                                      (and
                                       (HasType
                                        @x11
                                        (Tm_refine_4120e8e24add6e16b0b8fe648f1688be @x0 @x1 @x4))
                                       ;; def=Prims.fst(322,26-322,41); use=FStar.OrdSet.fst(77,14-77,64)
                                       (= @x11 (FStar.OrdSet.liat_direct @x0 @x1 @x4))
                                       ;; def=FStar.OrdSet.fst(77,14-77,64); use=FStar.OrdSet.fst(77,14-77,64)
                                       (= (FStar.OrdSet.liat_direct @x0 @x1 @x4) @x11))
                                      ;; def=FStar.OrdSet.fst(73,34-73,44); use=FStar.OrdSet.fst(77,53-77,54)
                                      (or
                                       label_7
                                       ;; def=FStar.OrdSet.fst(73,34-73,44); use=FStar.OrdSet.fst(77,53-77,54)
                                       (not (= @x4 (FStar.OrdSet.empty @x0 @x1)))))
                                     :qid @query.12)))
                                  :qid @query.11)))
                               :qid @query.10))))
                           :qid @query.9))))
                       :qid @query.7)))
                    :qid @query.6)))
                 :qid @query.5))))
             :qid @query.4))
           ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(76,41-77,67)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x0 @x1))
               ;; def=FStar.OrdSet.fst(23,32-77,64); use=FStar.OrdSet.fst(76,41-77,67)
               (= (Tm_abs_b841398de4310a47ebb592973ed6b50f @x0 @x1) @x4))
              ;; def=Prims.fst(409,29-409,97); use=FStar.OrdSet.fst(76,41-76,57)
              (and
               ;; def=FStar.OrdSet.fst(24,28-24,85); use=FStar.OrdSet.fst(76,41-76,57)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1))
                   (let
                     ((@lb6
                       (Prims.op_disEquality
                        (Prims.list U_zero @x0)
                        (Prims.__proj__Cons__item__tl U_zero @x0 @x5)
                        (Prims.Nil U_zero @x0))))
                    (implies
                     (= @lb6 (BoxBool true))
                     ;; def=FStar.OrdSet.fst(77,28-77,54); use=FStar.OrdSet.fst(76,41-76,57)
                     (=
                      (FStar.OrdSet.liat_direct
                       @x0
                       @x1
                       (Prims.__proj__Cons__item__tl U_zero @x0 @x5))
                      (FStar.OrdSet.liat_lib @x0 @x1 (Prims.__proj__Cons__item__tl U_zero @x0 @x5))))))
                  (let
                    ((@lb6 (Prims.op_disEquality (Prims.list U_zero @x0) @x5 (Prims.Nil U_zero @x0))))
                   (implies
                    (= @lb6 (BoxBool true))
                    ;; def=FStar.OrdSet.fst(77,28-77,54); use=FStar.OrdSet.fst(76,41-76,57)
                    (or
                     label_8
                     ;; def=FStar.OrdSet.fst(77,28-77,54); use=FStar.OrdSet.fst(76,41-76,57)
                     (= (FStar.OrdSet.liat_direct @x0 @x1 @x5) (FStar.OrdSet.liat_lib @x0 @x1 @x5))))))
                 :qid @query.14))
               ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(76,41-76,57)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Prims.unit)
                   (let
                     ((@lb6
                       (Prims.op_disEquality (Prims.list U_zero @x0) @x2 (Prims.Nil U_zero @x0))))
                    (implies
                     (= @lb6 (BoxBool true))
                     ;; def=FStar.OrdSet.fst(77,28-77,54); use=FStar.OrdSet.fst(76,41-76,57)
                     (= (FStar.OrdSet.liat_direct @x0 @x1 @x2) (FStar.OrdSet.liat_lib @x0 @x1 @x2)))))
                  ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(76,41-76,57)
                  (Valid
                   ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(76,41-76,57)
                   (ApplyTT @x3 @x5)))
                 :qid @query.15))))
             :qid @query.13))))
         :qid @query.2))))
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

; QUERY ID: (FStar.OrdSet.liat_eq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype) (f: FStar.OrdSet.cmp a).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (s: FStar.OrdSet.ordset a f).
;     (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;     Prims.hasEq (FStar.OrdSet.ordset a f)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let liat_eq’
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
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
      ;; def=FStar.OrdSet.fst(76,41-77,67); use=FStar.OrdSet.fst(76,41-77,67)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
         ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(75,33-75,34)
         (or
          label_1
          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(76,41-77,67)
          (Valid
           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(76,41-77,67)
           (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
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

; QUERY ID: (FStar.OrdSet.liat_eq, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : (forall (a: Prims.eqtype) (f: FStar.OrdSet.cmp a).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     forall (s: FStar.OrdSet.ordset a f).
;       (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;       Prims.hasEq (FStar.OrdSet.ordset a f)) /\
; (forall (a: Prims.eqtype)
;     (f: FStar.OrdSet.cmp a)
;     (s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty}).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     forall (l: FStar.OrdSet.ordset a f).
;       (forall (x: a). FStar.OrdSet.mem x l = (FStar.OrdSet.mem x s && x <> FStar.OrdSet.last s)) ==>
;       Prims.hasEq (FStar.OrdSet.ordset a f) /\
;       (forall (return_val: Prims.eqtype).
;           return_val == FStar.OrdSet.ordset a f ==>
;           (forall (any_result: Prims.bool).
;               FStar.OrdSet.tail s <> FStar.OrdSet.empty == any_result ==>
;               (forall (k: Prims.pure_post Prims.prop).
;                   (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;                   FStar.OrdSet.tail s <> FStar.OrdSet.empty == true ==>
;                   Prims.hasEq (FStar.OrdSet.ordset a f)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.OrdSet.liat’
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
   ;; def=FStar.OrdSet.fsti(55,0-58,4); use=FStar.OrdSet.fsti(55,0-58,4)
   (and
    ;; def=FStar.OrdSet.fsti(55,0-58,4); use=FStar.OrdSet.fsti(55,0-58,4)
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
       ;; def=FStar.OrdSet.fsti(55,13-58,4); use=FStar.OrdSet.fsti(55,13-58,4)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(55,47-55,48)
          (or
           label_1
           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(55,47-55,48)
           (Valid
            ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(55,47-55,48)
            (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
         :qid @query.1)))
      :qid @query))
    ;; def=FStar.OrdSet.fsti(55,0-58,4); use=FStar.OrdSet.fsti(55,0-58,4)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.eqtype)
        (HasType @x1 (FStar.OrdSet.cmp @x0))
        (HasType @x2 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1)))
       ;; def=FStar.OrdSet.fsti(55,13-58,4); use=FStar.OrdSet.fsti(55,13-58,4)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (FStar.OrdSet.ordset @x0 @x1))
           ;; def=FStar.OrdSet.fsti(56,4-56,52); use=FStar.OrdSet.fsti(56,4-56,52)
           (forall ((@x4 Term))
            (! (implies
              (HasType @x4 @x0)
              ;; def=FStar.OrdSet.fsti(56,15-56,51); use=FStar.OrdSet.fsti(56,15-56,51)
              (=
               (FStar.OrdSet.mem @x0 @x1 @x4 @x3)
               (Prims.op_AmpAmp
                (FStar.OrdSet.mem @x0 @x1 @x4 @x2)
                (Prims.op_disEquality @x0 @x4 (FStar.OrdSet.last @x0 @x1 @x2)))))
             :qid @query.4)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fsti(56,4-57,73)
          (and
           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(57,8-57,12)
           (or
            label_2
            ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(57,8-57,12)
            (Valid
             ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(57,8-57,12)
             (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.OrdSet.fsti(56,4-57,73)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.eqtype)
               ;; def=Prims.fst(322,26-322,41); use=FStar.OrdSet.fsti(56,4-57,73)
               (= @x4 (FStar.OrdSet.ordset @x0 @x1)))
              ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fsti(56,4-57,73)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.bool)
                  ;; def=FStar.OrdSet.fsti(57,8-57,23); use=FStar.OrdSet.fsti(57,8-57,23)
                  (=
                   (Prims.op_disEquality
                    (FStar.OrdSet.ordset @x0 @x1)
                    (FStar.OrdSet.tail @x0 @x1 @x2)
                    (FStar.OrdSet.empty @x0 @x1))
                   @x5))
                 ;; def=FStar.OrdSet.fsti(55,66-58,4); use=FStar.OrdSet.fsti(55,66-58,4)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 (Prims.pure_post U_zero Prims.prop))
                     ;; def=Prims.fst(368,29-368,90); use=FStar.OrdSet.fsti(56,4-57,73)
                     (forall ((@x7 Term))
                      (! ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fsti(56,4-57,73)
                       (Valid
                        ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fsti(56,4-57,73)
                        (ApplyTT @x6 @x7))
                       :pattern ((ApplyTT @x6 @x7))
                       :qid @query.8))
                     ;; def=FStar.OrdSet.fsti(57,8-57,23); use=FStar.OrdSet.fsti(57,8-57,23)
                     (=
                      (Prims.op_disEquality
                       (FStar.OrdSet.ordset @x0 @x1)
                       (FStar.OrdSet.tail @x0 @x1 @x2)
                       (FStar.OrdSet.empty @x0 @x1))
                      (BoxBool true)))
                    ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(57,30-57,31)
                    (or
                     label_3
                     ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(57,30-57,31)
                     (Valid
                      ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(57,30-57,31)
                      (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
                   :qid @query.7)))
                :qid @query.6)))
             :qid @query.5))))
         :qid @query.3)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.OrdSet.liat, 1)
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

; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.OrdSet.cmp a)
;   (s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty}).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     FStar.OrdSet.liat_direct s = FStar.OrdSet.liat_lib s ==>
;     FStar.OrdSet.sorted f (FStar.OrdSet.liat_lib s) /\
;     (forall (x: a).
;         FStar.OrdSet.mem x (FStar.OrdSet.liat_lib s) =
;         (FStar.OrdSet.mem x s && x <> FStar.OrdSet.last s)) /\
;     (match FStar.OrdSet.tail s <> FStar.OrdSet.empty with
;       | true ->
;         FStar.OrdSet.liat_lib s <> FStar.OrdSet.empty &&
;         FStar.OrdSet.head s = FStar.OrdSet.head (FStar.OrdSet.liat_lib s)
;       | _ -> Prims.l_True)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let liat’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.OrdSet.cmp @x0))
       (HasType @x2 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(79,19-79,26)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 Prims.unit)
          ;; def=FStar.OrdSet.fst(76,10-76,38); use=FStar.OrdSet.fst(79,19-79,26)
          (= (FStar.OrdSet.liat_direct @x0 @x1 @x2) (FStar.OrdSet.liat_lib @x0 @x1 @x2)))
         ;; def=FStar.OrdSet.fsti(56,4-57,73); use=FStar.OrdSet.fst(79,30-79,40)
         (and
          ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(79,30-79,40)
          (or
           label_1
           ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(79,30-79,40)
           (BoxBool_proj_0 (FStar.OrdSet.sorted @x0 @x1 (FStar.OrdSet.liat_lib @x0 @x1 @x2))))
          ;; def=FStar.OrdSet.fsti(56,4-56,52); use=FStar.OrdSet.fst(79,30-79,40)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 @x0)
             ;; def=FStar.OrdSet.fsti(56,15-56,51); use=FStar.OrdSet.fst(79,30-79,40)
             (or
              label_2
              ;; def=FStar.OrdSet.fsti(56,15-56,51); use=FStar.OrdSet.fst(79,30-79,40)
              (=
               (FStar.OrdSet.mem @x0 @x1 @x4 (FStar.OrdSet.liat_lib @x0 @x1 @x2))
               (Prims.op_AmpAmp
                (FStar.OrdSet.mem @x0 @x1 @x4 @x2)
                (Prims.op_disEquality @x0 @x4 (FStar.OrdSet.last @x0 @x1 @x2))))))
            :qid @query.2))
          (let
            ((@lb4
              (Prims.op_disEquality
               (FStar.OrdSet.ordset @x0 @x1)
               (FStar.OrdSet.tail @x0 @x1 @x2)
               (FStar.OrdSet.empty @x0 @x1))))
           (implies
            (= @lb4 (BoxBool true))
            ;; def=FStar.OrdSet.fsti(57,29-57,62); use=FStar.OrdSet.fst(79,30-79,40)
            (and
             ;; def=FStar.OrdSet.fst(79,30-79,40); use=FStar.OrdSet.fst(79,30-79,40)
             (or
              label_3
              (BoxBool_proj_0
               (Prims.op_disEquality
                (FStar.OrdSet.ordset @x0 @x1)
                (FStar.OrdSet.liat_lib @x0 @x1 @x2)
                (FStar.OrdSet.empty @x0 @x1))))
             ;; def=FStar.OrdSet.fst(79,30-79,40); use=FStar.OrdSet.fst(79,30-79,40)
             (or
              label_4
              (BoxBool_proj_0
               (Prims.op_Equality
                @x0
                (FStar.OrdSet.head @x0 @x1 @x2)
                (FStar.OrdSet.head @x0 @x1 (FStar.OrdSet.liat_lib @x0 @x1 @x2))))))))))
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

; QUERY ID: (FStar.OrdSet.liat, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype) (f: FStar.OrdSet.cmp a).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (s: FStar.OrdSet.ordset a f).
;     (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;     Prims.hasEq (FStar.OrdSet.ordset a f)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let liat’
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
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
      ;; def=FStar.OrdSet.fst(79,19-79,40); use=FStar.OrdSet.fst(79,19-79,40)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
         ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(79,4-79,8)
         (or
          label_1
          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(79,19-79,40)
          (Valid
           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(79,19-79,40)
           (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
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

; QUERY ID: (FStar.OrdSet.liat, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : (forall (a: Prims.eqtype) (f: FStar.OrdSet.cmp a).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     forall (s: FStar.OrdSet.ordset a f).
;       (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;       Prims.hasEq (FStar.OrdSet.ordset a f)) /\
; (forall (a: Prims.eqtype)
;     (f: FStar.OrdSet.cmp a)
;     (s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty}).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     forall (p: FStar.OrdSet.ordset a f & a).
;       (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;       Prims.hasEq (FStar.OrdSet.ordset a f & a))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.OrdSet.unsnoc’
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
   ;; def=FStar.OrdSet.fsti(60,0-62,4); use=FStar.OrdSet.fsti(60,0-62,4)
   (and
    ;; def=FStar.OrdSet.fsti(60,0-62,4); use=FStar.OrdSet.fsti(60,0-62,4)
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
       ;; def=FStar.OrdSet.fsti(60,15-62,4); use=FStar.OrdSet.fsti(60,15-62,4)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(60,49-60,50)
          (or
           label_1
           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(60,49-60,50)
           (Valid
            ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(60,49-60,50)
            (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
         :qid @query.1)))
      :qid @query))
    ;; def=FStar.OrdSet.fsti(60,0-62,4); use=FStar.OrdSet.fsti(60,0-62,4)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 Prims.eqtype)
        (HasType @x1 (FStar.OrdSet.cmp @x0))
        (HasType @x2 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1)))
       ;; def=FStar.OrdSet.fsti(60,15-62,4); use=FStar.OrdSet.fsti(60,15-62,4)
       (forall ((@x3 Term))
        (! (implies
          (HasType
           @x3
           (FStar.Pervasives.Native.tuple2 U_zero U_zero (FStar.OrdSet.ordset @x0 @x1) @x0))
          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(61,4-61,5)
          (or
           label_2
           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(61,4-61,5)
           (Valid
            ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(61,4-61,5)
            (Prims.hasEq
             U_zero
             (FStar.Pervasives.Native.tuple2 U_zero U_zero (FStar.OrdSet.ordset @x0 @x1) @x0)))))
         :qid @query.3)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.OrdSet.unsnoc, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.OrdSet.liat (Term Term Term) Term)
(declare-fun Tm_refine_58d5bc8a1bc5d67357e03d8c2a3a12c9 (Term Term Term) Term)
; Equation for FStar.OrdSet.liat
;;; Fact-ids: Name FStar.OrdSet.liat; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(79,4-79,8); use=FStar.OrdSet.fst(79,4-79,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.OrdSet.liat @x0 @x1 @x2) (FStar.OrdSet.liat_lib @x0 @x1 @x2))
    :pattern ((FStar.OrdSet.liat @x0 @x1 @x2))
    :qid equation_FStar.OrdSet.liat))
  :named equation_FStar.OrdSet.liat))
; haseq for Tm_refine_58d5bc8a1bc5d67357e03d8c2a3a12c9
;;; Fact-ids: Name FStar.OrdSet.liat; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(55,66-58,4); use=FStar.OrdSet.fst(79,4-79,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_58d5bc8a1bc5d67357e03d8c2a3a12c9 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_58d5bc8a1bc5d67357e03d8c2a3a12c9 @x0 @x1 @x2))))
    :qid haseqTm_refine_58d5bc8a1bc5d67357e03d8c2a3a12c9))
  :named haseqTm_refine_58d5bc8a1bc5d67357e03d8c2a3a12c9))
; refinement_interpretation
;;; Fact-ids: Name FStar.OrdSet.liat; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(55,66-58,4); use=FStar.OrdSet.fst(79,4-79,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_58d5bc8a1bc5d67357e03d8c2a3a12c9 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.OrdSet.ordset @x2 @x3))
      ;; def=FStar.OrdSet.fsti(56,4-56,52); use=FStar.OrdSet.fst(79,4-79,8)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x2)
         ;; def=FStar.OrdSet.fsti(56,15-56,51); use=FStar.OrdSet.fst(79,4-79,8)
         (=
          (FStar.OrdSet.mem @x2 @x3 @x5 @x1)
          (Prims.op_AmpAmp
           (FStar.OrdSet.mem @x2 @x3 @x5 @x4)
           (Prims.op_disEquality @x2 @x5 (FStar.OrdSet.last @x2 @x3 @x4)))))
        :qid refinement_interpretation_Tm_refine_58d5bc8a1bc5d67357e03d8c2a3a12c9.1))
      (let
        ((@lb5
          (Prims.op_disEquality
           (FStar.OrdSet.ordset @x2 @x3)
           (FStar.OrdSet.tail @x2 @x3 @x4)
           (FStar.OrdSet.empty @x2 @x3))))
       (implies
        (= @lb5 (BoxBool true))
        ;; def=FStar.OrdSet.fsti(57,29-57,62); use=FStar.OrdSet.fst(79,4-79,8)
        (and
         (BoxBool_proj_0
          (Prims.op_disEquality (FStar.OrdSet.ordset @x2 @x3) @x1 (FStar.OrdSet.empty @x2 @x3)))
         (BoxBool_proj_0
          (Prims.op_Equality @x2 (FStar.OrdSet.head @x2 @x3 @x4) (FStar.OrdSet.head @x2 @x3 @x1))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_58d5bc8a1bc5d67357e03d8c2a3a12c9 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_58d5bc8a1bc5d67357e03d8c2a3a12c9))
  :named refinement_interpretation_Tm_refine_58d5bc8a1bc5d67357e03d8c2a3a12c9))
; refinement kinding
;;; Fact-ids: Name FStar.OrdSet.liat; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(55,66-58,4); use=FStar.OrdSet.fst(79,4-79,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_58d5bc8a1bc5d67357e03d8c2a3a12c9 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_58d5bc8a1bc5d67357e03d8c2a3a12c9 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_58d5bc8a1bc5d67357e03d8c2a3a12c9))
  :named refinement_kinding_Tm_refine_58d5bc8a1bc5d67357e03d8c2a3a12c9))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.liat; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(79,4-79,8); use=FStar.OrdSet.fst(79,4-79,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1)))
     (HasType
      (FStar.OrdSet.liat @x0 @x1 @x2)
      (Tm_refine_58d5bc8a1bc5d67357e03d8c2a3a12c9 @x0 @x1 @x2)))
    :pattern ((FStar.OrdSet.liat @x0 @x1 @x2))
    :qid typing_FStar.OrdSet.liat))
  :named typing_FStar.OrdSet.liat))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.OrdSet.cmp a)
;   (s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty}).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit).
;     FStar.OrdSet.liat_direct s = FStar.OrdSet.liat_lib s ==>
;     (forall (pure_result: Prims.unit).
;         FStar.OrdSet.last_direct s = FStar.OrdSet.last_lib s ==>
;         (FStar.OrdSet.sorted f s /\ s <> FStar.OrdSet.empty ==> FStar.List.Tot.Base.length s > 0) /\
;         (forall (any_result: s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty}).
;             s == any_result ==>
;             (forall (any_result: Prims.list a & a).
;                 FStar.List.Tot.Base.unsnoc s == any_result ==>
;                 FStar.OrdSet.sorted f (FStar.Pervasives.Native.fst any_result) /\
;                 (forall (return_val: FStar.OrdSet.ordset a f).
;                     return_val == FStar.Pervasives.Native.fst any_result ==>
;                     (forall (any_result: FStar.OrdSet.ordset a f & a).
;                         (FStar.Pervasives.Native.fst any_result,
;                         FStar.Pervasives.Native.snd any_result) ==
;                         any_result ==>
;                         (FStar.Pervasives.Native.fst any_result,
;                         FStar.Pervasives.Native.snd any_result) =
;                         (FStar.OrdSet.liat s,
;                         FStar.OrdSet.last s))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let unsnoc’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.OrdSet.cmp @x0))
       (HasType @x2 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(82,2-82,9)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 Prims.unit)
          ;; def=FStar.OrdSet.fst(76,10-76,38); use=FStar.OrdSet.fst(82,2-82,9)
          (= (FStar.OrdSet.liat_direct @x0 @x1 @x2) (FStar.OrdSet.liat_lib @x0 @x1 @x2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(83,2-83,9)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=FStar.OrdSet.fst(60,10-60,38); use=FStar.OrdSet.fst(83,2-83,9)
             (= (FStar.OrdSet.last_direct @x0 @x1 @x2) (FStar.OrdSet.last_lib @x0 @x1 @x2)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(82,2-85,16)
            (and
             (implies
              ;; def=FStar.OrdSet.fsti(60,49-60,59); use=FStar.OrdSet.fst(84,31-84,32)
              (and
               ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(84,31-84,32)
               (BoxBool_proj_0 (FStar.OrdSet.sorted @x0 @x1 @x2))
               ;; def=FStar.OrdSet.fsti(60,49-60,59); use=FStar.OrdSet.fst(84,31-84,32)
               (not (= @x2 (FStar.OrdSet.empty @x0 @x1))))
              ;; def=FStar.List.Tot.Base.fst(482,32-482,44); use=FStar.OrdSet.fst(84,31-84,32)
              (or
               label_1
               ;; def=FStar.List.Tot.Base.fst(482,32-482,44); use=FStar.OrdSet.fst(84,31-84,32)
               (>
                (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x0 @x2))
                (BoxInt_proj_0 (BoxInt 0)))))
             ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(82,2-85,16)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1))
                 ;; def=FStar.List.Tot.Base.fst(482,23-482,24); use=FStar.OrdSet.fst(82,2-85,16)
                 (= @x2 @x5))
                ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(82,2-85,16)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType
                     @x6
                     (FStar.Pervasives.Native.tuple2 U_zero U_zero (Prims.list U_zero @x0) @x0))
                    ;; def=FStar.OrdSet.fst(84,6-84,32); use=FStar.OrdSet.fst(84,6-84,32)
                    (= (FStar.List.Tot.Base.unsnoc U_zero @x0 @x2) @x6))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(82,2-85,16)
                   (and
                    ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(85,3-85,8)
                    (or
                     label_2
                     ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(85,3-85,8)
                     (BoxBool_proj_0
                      (FStar.OrdSet.sorted
                       @x0
                       @x1
                       (FStar.Pervasives.Native.fst U_zero U_zero (Prims.list U_zero @x0) @x0 @x6))))
                    ;; def=Prims.fst(322,2-322,58); use=FStar.OrdSet.fst(82,2-85,16)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 (FStar.OrdSet.ordset @x0 @x1))
                        ;; def=Prims.fst(322,26-322,41); use=FStar.OrdSet.fst(82,2-85,16)
                        (=
                         @x7
                         (FStar.Pervasives.Native.fst U_zero U_zero (Prims.list U_zero @x0) @x0 @x6)))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(82,2-85,16)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType
                            @x8
                            (FStar.Pervasives.Native.tuple2
                             U_zero
                             U_zero
                             (FStar.OrdSet.ordset @x0 @x1)
                             @x0))
                           ;; def=FStar.OrdSet.fsti(60,68-62,4); use=FStar.OrdSet.fst(82,2-85,16)
                           (=
                            (FStar.Pervasives.Native.Mktuple2
                             U_zero
                             U_zero
                             (FStar.OrdSet.ordset @x0 @x1)
                             @x0
                             (FStar.Pervasives.Native.fst
                              U_zero
                              U_zero
                              (Prims.list U_zero @x0)
                              @x0
                              @x6)
                             (FStar.Pervasives.Native.snd
                              U_zero
                              U_zero
                              (Prims.list U_zero @x0)
                              @x0
                              @x6))
                            @x8))
                          ;; def=FStar.OrdSet.fsti(61,4-61,24); use=FStar.OrdSet.fst(85,2-85,16)
                          (or
                           label_3
                           ;; def=FStar.OrdSet.fsti(61,4-61,24); use=FStar.OrdSet.fst(85,2-85,16)
                           (=
                            (FStar.Pervasives.Native.Mktuple2
                             U_zero
                             U_zero
                             (FStar.OrdSet.ordset @x0 @x1)
                             @x0
                             (FStar.Pervasives.Native.fst
                              U_zero
                              U_zero
                              (Prims.list U_zero @x0)
                              @x0
                              @x6)
                             (FStar.Pervasives.Native.snd
                              U_zero
                              U_zero
                              (Prims.list U_zero @x0)
                              @x0
                              @x6))
                            (FStar.Pervasives.Native.Mktuple2
                             U_zero
                             U_zero
                             (FStar.OrdSet.ordset @x0 @x1)
                             @x0
                             (FStar.OrdSet.liat @x0 @x1 @x2)
                             (FStar.OrdSet.last @x0 @x1 @x2)))))
                         :qid @query.6)))
                      :qid @query.5))))
                  :qid @query.4)))
               :qid @query.3))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.OrdSet.unsnoc, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype) (f: FStar.OrdSet.cmp a).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (s: FStar.OrdSet.ordset a f).
;     (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;     Prims.hasEq (FStar.OrdSet.ordset a f)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let unsnoc’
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
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
      ;; def=FStar.OrdSet.fst(82,2-85,16); use=FStar.OrdSet.fst(82,2-85,16)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
         ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(81,4-81,10)
         (or
          label_1
          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(82,2-85,16)
          (Valid
           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(82,2-85,16)
           (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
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

; QUERY ID: (FStar.OrdSet.unsnoc, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype) (f: FStar.OrdSet.cmp a) (s: FStar.OrdSet.ordset a f).
;   (* - Could not prove post-condition *)
;   FStar.OrdSet.sorted f s ==>
;   FStar.OrdSet.sorted f s /\ (forall (x: a). FStar.List.Tot.Base.mem x s = FStar.OrdSet.mem x s)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let as_list’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.OrdSet.cmp @x0))
       (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
       ;; def=FStar.OrdSet.fst(87,66-87,76); use=FStar.OrdSet.fst(87,81-87,82)
       (BoxBool_proj_0 (FStar.OrdSet.sorted @x0 @x1 @x2)))
      ;; def=FStar.OrdSet.fsti(65,2-66,42); use=FStar.OrdSet.fst(87,81-87,82)
      (and
       ;; def=FStar.OrdSet.fsti(65,2-65,12); use=FStar.OrdSet.fst(87,81-87,82)
       (or
        label_1
        ;; def=FStar.OrdSet.fsti(65,2-65,12); use=FStar.OrdSet.fst(87,81-87,82)
        (BoxBool_proj_0 (FStar.OrdSet.sorted @x0 @x1 @x2)))
       ;; def=FStar.OrdSet.fsti(66,2-66,42); use=FStar.OrdSet.fst(87,81-87,82)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 @x0)
          ;; def=FStar.OrdSet.fsti(66,13-66,41); use=FStar.OrdSet.fst(87,81-87,82)
          (or
           label_2
           ;; def=FStar.OrdSet.fsti(66,13-66,41); use=FStar.OrdSet.fst(87,81-87,82)
           (= (FStar.List.Tot.Base.mem @x0 @x3 @x2) (FStar.OrdSet.mem @x0 @x1 @x3 @x2))))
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

; QUERY ID: (FStar.OrdSet.as_list, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.OrdSet.as_list (Term Term Term) Term)
(declare-fun Tm_refine_5fff8da0311814467259576ee670e72d (Term Term Term) Term)
; Equation for FStar.OrdSet.as_list
;;; Fact-ids: Name FStar.OrdSet.as_list; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(87,4-87,11); use=FStar.OrdSet.fst(87,4-87,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.OrdSet.as_list @x0 @x1 @x2) @x2)
    :pattern ((FStar.OrdSet.as_list @x0 @x1 @x2))
    :qid equation_FStar.OrdSet.as_list))
  :named equation_FStar.OrdSet.as_list))
; haseq for Tm_refine_5fff8da0311814467259576ee670e72d
;;; Fact-ids: Name FStar.OrdSet.as_list; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(64,56-67,2); use=FStar.OrdSet.fst(87,4-87,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5fff8da0311814467259576ee670e72d @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5fff8da0311814467259576ee670e72d @x0 @x1 @x2))))
    :qid haseqTm_refine_5fff8da0311814467259576ee670e72d))
  :named haseqTm_refine_5fff8da0311814467259576ee670e72d))
; refinement_interpretation
;;; Fact-ids: Name FStar.OrdSet.as_list; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(64,56-67,2); use=FStar.OrdSet.fst(87,4-87,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5fff8da0311814467259576ee670e72d @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.OrdSet.fsti(65,2-65,12); use=FStar.OrdSet.fst(87,4-87,11)
      (BoxBool_proj_0 (FStar.OrdSet.sorted @x2 @x3 @x1))
      ;; def=FStar.OrdSet.fsti(66,2-66,42); use=FStar.OrdSet.fst(87,4-87,11)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x2)
         ;; def=FStar.OrdSet.fsti(66,13-66,41); use=FStar.OrdSet.fst(87,4-87,11)
         (= (FStar.List.Tot.Base.mem @x2 @x5 @x1) (FStar.OrdSet.mem @x2 @x3 @x5 @x4)))
        :qid refinement_interpretation_Tm_refine_5fff8da0311814467259576ee670e72d.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5fff8da0311814467259576ee670e72d @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_5fff8da0311814467259576ee670e72d))
  :named refinement_interpretation_Tm_refine_5fff8da0311814467259576ee670e72d))
; refinement kinding
;;; Fact-ids: Name FStar.OrdSet.as_list; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(64,56-67,2); use=FStar.OrdSet.fst(87,4-87,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_5fff8da0311814467259576ee670e72d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5fff8da0311814467259576ee670e72d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5fff8da0311814467259576ee670e72d))
  :named refinement_kinding_Tm_refine_5fff8da0311814467259576ee670e72d))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.as_list; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(87,4-87,11); use=FStar.OrdSet.fst(87,4-87,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (FStar.OrdSet.ordset @x0 @x1)))
     (HasType
      (FStar.OrdSet.as_list @x0 @x1 @x2)
      (Tm_refine_5fff8da0311814467259576ee670e72d @x0 @x1 @x2)))
    :pattern ((FStar.OrdSet.as_list @x0 @x1 @x2))
    :qid typing_FStar.OrdSet.as_list))
  :named typing_FStar.OrdSet.as_list))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (a: Prims.eqtype) (f: FStar.OrdSet.cmp a) (x: a) (s: FStar.OrdSet.ordset a f).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (l: FStar.OrdSet.ordset a f)
;     (b:
;     l:
;     Prims.list a
;       { FStar.OrdSet.sorted f l /\
;         (forall (x: a). FStar.List.Tot.Base.mem x l = FStar.OrdSet.mem x s) }).
;     FStar.OrdSet.as_list s == b ==>
;     (forall (b:
;         l:
;         Prims.list a
;           { FStar.OrdSet.sorted f l /\
;             (forall (x: a). FStar.List.Tot.Base.mem x l = FStar.OrdSet.mem x l) }).
;         FStar.OrdSet.as_list l == b ==>
;         Cons? b ==>
;         (FStar.OrdSet.sorted f b /\
;           (forall (x: a). FStar.List.Tot.Base.mem x b = FStar.OrdSet.mem x l) ==>
;           FStar.OrdSet.sorted f b /\ b <> FStar.OrdSet.empty) /\
;         (~(FStar.OrdSet.head b = x) ==>
;           Cons? b ==>
;           (FStar.OrdSet.sorted f b /\
;             (forall (x: a). FStar.List.Tot.Base.mem x b = FStar.OrdSet.mem x l) ==>
;             FStar.OrdSet.sorted f b /\ b <> FStar.OrdSet.empty) /\
;           (forall (any_result:
;               l:
;               Prims.list a
;                 { FStar.OrdSet.sorted f l /\
;                   (forall (x: a). FStar.List.Tot.Base.mem x l = FStar.OrdSet.mem x l) }).
;               b == any_result ==>
;               (forall (any_result: a).
;                   FStar.OrdSet.head b == any_result ==>
;                   FStar.OrdSet.sorted f b /\
;                   (forall (x: a). FStar.List.Tot.Base.mem x b = FStar.OrdSet.mem x s) ==>
;                   FStar.OrdSet.sorted f b /\ b <> FStar.OrdSet.empty))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.OrdSet.insert'’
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
   ;; def=FStar.OrdSet.fst(89,0-93,80); use=FStar.OrdSet.fst(89,0-93,80)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.OrdSet.cmp @x0))
       (HasType @x2 @x0)
       (HasType @x3 (FStar.OrdSet.ordset @x0 @x1)))
      ;; def=FStar.OrdSet.fst(89,16-93,80); use=FStar.OrdSet.fst(89,16-93,80)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (FStar.OrdSet.ordset @x0 @x1))
          (HasType @x5 (Tm_refine_5fff8da0311814467259576ee670e72d @x0 @x1 @x3))
          ;; def=FStar.OrdSet.fst(90,40-90,53); use=FStar.OrdSet.fst(90,40-90,53)
          (= (FStar.OrdSet.as_list @x0 @x1 @x3) @x5))
         ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(90,20-93,80)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 (Tm_refine_5fff8da0311814467259576ee670e72d @x0 @x1 @x4))
             ;; def=FStar.OrdSet.fst(90,61-90,74); use=FStar.OrdSet.fst(90,61-90,74)
             (= (FStar.OrdSet.as_list @x0 @x1 @x4) @x6)
             ;; def=FStar.OrdSet.fst(91,29-91,36); use=FStar.OrdSet.fst(91,29-91,36)
             (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x0 @x6)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(92,37-93,76)
            (and
             (implies
              ;; def=FStar.OrdSet.fsti(65,2-66,42); use=FStar.OrdSet.fst(92,48-92,49)
              (and
               ;; def=FStar.OrdSet.fsti(65,2-65,12); use=FStar.OrdSet.fst(92,48-92,49)
               (BoxBool_proj_0 (FStar.OrdSet.sorted @x0 @x1 @x6))
               ;; def=FStar.OrdSet.fsti(66,2-66,42); use=FStar.OrdSet.fst(92,48-92,49)
               (forall ((@x7 Term))
                (! (implies
                  (HasType @x7 @x0)
                  ;; def=FStar.OrdSet.fsti(66,13-66,41); use=FStar.OrdSet.fst(92,48-92,49)
                  (= (FStar.List.Tot.Base.mem @x0 @x7 @x6) (FStar.OrdSet.mem @x0 @x1 @x7 @x4)))
                 :qid @query.3)))
              ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(92,48-92,49)
              (and
               ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(92,48-92,49)
               (or
                label_1
                ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(92,48-92,49)
                (BoxBool_proj_0 (FStar.OrdSet.sorted @x0 @x1 @x6)))
               ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(92,48-92,49)
               (or
                label_2
                ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(92,48-92,49)
                (not (= @x6 (FStar.OrdSet.empty @x0 @x1))))))
             (implies
              ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(92,37-93,76)
              (and
               ;; def=FStar.OrdSet.fst(92,37-92,53); use=FStar.OrdSet.fst(92,37-92,53)
               (not
                ;; def=FStar.OrdSet.fst(92,37-92,53); use=FStar.OrdSet.fst(92,37-92,53)
                (= (FStar.OrdSet.head @x0 @x1 @x6) @x2))
               ;; def=FStar.OrdSet.fst(93,37-93,44); use=FStar.OrdSet.fst(93,37-93,44)
               (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x0 @x5)))
              ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(93,36-93,76)
              (and
               (implies
                ;; def=FStar.OrdSet.fsti(65,2-66,42); use=FStar.OrdSet.fst(93,59-93,60)
                (and
                 ;; def=FStar.OrdSet.fsti(65,2-65,12); use=FStar.OrdSet.fst(93,59-93,60)
                 (BoxBool_proj_0 (FStar.OrdSet.sorted @x0 @x1 @x6))
                 ;; def=FStar.OrdSet.fsti(66,2-66,42); use=FStar.OrdSet.fst(93,59-93,60)
                 (forall ((@x7 Term))
                  (! (implies
                    (HasType @x7 @x0)
                    ;; def=FStar.OrdSet.fsti(66,13-66,41); use=FStar.OrdSet.fst(93,59-93,60)
                    (= (FStar.List.Tot.Base.mem @x0 @x7 @x6) (FStar.OrdSet.mem @x0 @x1 @x7 @x4)))
                   :qid @query.4)))
                ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(93,59-93,60)
                (and
                 ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(93,59-93,60)
                 (or
                  label_3
                  ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(93,59-93,60)
                  (BoxBool_proj_0 (FStar.OrdSet.sorted @x0 @x1 @x6)))
                 ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(93,59-93,60)
                 (or
                  label_4
                  ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(93,59-93,60)
                  (not (= @x6 (FStar.OrdSet.empty @x0 @x1))))))
               ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(93,36-93,76)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType @x7 (Tm_refine_5fff8da0311814467259576ee670e72d @x0 @x1 @x4))
                   ;; def=FStar.OrdSet.fsti(40,33-40,34); use=FStar.OrdSet.fst(93,36-93,76)
                   (= @x6 @x7))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(93,36-93,76)
                  (forall ((@x8 Term))
                   (! (implies
                     (and
                      (HasType @x8 @x0)
                      ;; def=FStar.OrdSet.fst(93,36-93,76); use=FStar.OrdSet.fst(93,36-93,76)
                      (= (FStar.OrdSet.head @x0 @x1 @x6) @x8)
                      ;; def=FStar.OrdSet.fsti(65,2-65,12); use=FStar.OrdSet.fst(93,74-93,75)
                      (BoxBool_proj_0 (FStar.OrdSet.sorted @x0 @x1 @x5))
                      ;; def=FStar.OrdSet.fsti(66,2-66,42); use=FStar.OrdSet.fst(93,74-93,75)
                      (forall ((@x9 Term))
                       (! (implies
                         (HasType @x9 @x0)
                         ;; def=FStar.OrdSet.fsti(66,13-66,41); use=FStar.OrdSet.fst(93,74-93,75)
                         (= (FStar.List.Tot.Base.mem @x0 @x9 @x5) (FStar.OrdSet.mem @x0 @x1 @x9 @x3)))
                        :qid @query.7)))
                     ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(93,74-93,75)
                     (and
                      ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(93,74-93,75)
                      (or
                       label_5
                       ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(93,74-93,75)
                       (BoxBool_proj_0 (FStar.OrdSet.sorted @x0 @x1 @x5)))
                      ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(93,74-93,75)
                      (or
                       label_6
                       ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(93,74-93,75)
                       (not (= @x5 (FStar.OrdSet.empty @x0 @x1))))))
                    :qid @query.6)))
                 :qid @query.5))))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.OrdSet.insert', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; uu___ : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; f : FStar.OrdSet.cmp _ (FStar.OrdSet.cmp _)
(declare-fun x_8ef5587a6264fd81b0d3cac747e5a773_1 () Term)
; binder_x_8ef5587a6264fd81b0d3cac747e5a773_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_8ef5587a6264fd81b0d3cac747e5a773_1
   (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_8ef5587a6264fd81b0d3cac747e5a773_1))
; x : _ (_)
(declare-fun x_157b99e815dc43d99415725267e9c452_2 () Term)
; binder_x_157b99e815dc43d99415725267e9c452_2
;;; Fact-ids: 
(assert
 (! (HasType x_157b99e815dc43d99415725267e9c452_2 x_9cd1733a5204f989dbb2f01d5984df93_0)
  :named binder_x_157b99e815dc43d99415725267e9c452_2))
; s : FStar.OrdSet.ordset _ f (FStar.OrdSet.ordset _ f)
(declare-fun x_3963c708585e84be8cb36ae94c32dace_3 () Term)
; binder_x_3963c708585e84be8cb36ae94c32dace_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_3963c708585e84be8cb36ae94c32dace_3
   (FStar.OrdSet.ordset x_9cd1733a5204f989dbb2f01d5984df93_0 x_8ef5587a6264fd81b0d3cac747e5a773_1))
  :named binder_x_3963c708585e84be8cb36ae94c32dace_3))
(declare-fun Tm_refine_12f23d9b65b31f9576927129bb306f2a (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(89,14-100,33); use=FStar.OrdSet.fst(89,14-100,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_12f23d9b65b31f9576927129bb306f2a @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_12f23d9b65b31f9576927129bb306f2a @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_12f23d9b65b31f9576927129bb306f2a))
  :named refinement_kinding_Tm_refine_12f23d9b65b31f9576927129bb306f2a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(89,14-100,33); use=FStar.OrdSet.fst(89,14-100,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_12f23d9b65b31f9576927129bb306f2a @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.OrdSet.ordset @x2 @x3))
      ;; def=FStar.OrdSet.fst(89,14-100,33); use=FStar.OrdSet.fst(89,14-100,33)
      ;; def=FStar.OrdSet.fst(89,14-100,33); use=FStar.OrdSet.fst(89,14-100,33)
      (or
       ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(95,2-100,33)
       (Valid
        ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(95,2-100,33)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         @x2
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.OrdSet.fst(89,14-100,33); use=FStar.OrdSet.fst(89,14-100,33)
       (and
        ;; def=FStar.OrdSet.fst(89,14-94,18); use=FStar.OrdSet.fst(89,14-94,18)
        (Valid
         ;; def=FStar.OrdSet.fst(89,14-94,18); use=FStar.OrdSet.fst(89,14-94,18)
         (Prims.op_Equals_Equals_Equals
          (U_succ U_zero)
          Prims.eqtype
          Prims.eqtype
          @x2
          x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.OrdSet.fst(89,27-100,33); use=FStar.OrdSet.fst(89,27-100,33)
        (or
         ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(95,2-100,33)
         (Valid
          ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(95,2-100,33)
          (Prims.precedes
           U_zero
           U_zero
           (FStar.OrdSet.cmp @x2)
           (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
           @x3
           x_8ef5587a6264fd81b0d3cac747e5a773_1))
         ;; def=FStar.OrdSet.fst(89,27-100,33); use=FStar.OrdSet.fst(89,27-100,33)
         (and
          ;; def=FStar.OrdSet.fst(89,27-94,21); use=FStar.OrdSet.fst(89,27-94,21)
          (Valid
           ;; def=FStar.OrdSet.fst(89,27-94,21); use=FStar.OrdSet.fst(89,27-94,21)
           (Prims.op_Equals_Equals_Equals
            U_zero
            (FStar.OrdSet.cmp @x2)
            (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
            @x3
            x_8ef5587a6264fd81b0d3cac747e5a773_1))
          ;; def=FStar.OrdSet.fst(89,38-100,33); use=FStar.OrdSet.fst(89,38-100,33)
          (or
           ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(95,2-100,33)
           (Valid
            ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(95,2-100,33)
            (Prims.precedes
             U_zero
             U_zero
             @x2
             x_9cd1733a5204f989dbb2f01d5984df93_0
             @x4
             x_157b99e815dc43d99415725267e9c452_2))
           ;; def=FStar.OrdSet.fst(89,38-100,33); use=FStar.OrdSet.fst(89,38-100,33)
           (and
            ;; def=FStar.OrdSet.fst(89,38-94,23); use=FStar.OrdSet.fst(89,38-94,23)
            (Valid
             ;; def=FStar.OrdSet.fst(89,38-94,23); use=FStar.OrdSet.fst(89,38-94,23)
             (Prims.op_Equals_Equals_Equals
              U_zero
              @x2
              x_9cd1733a5204f989dbb2f01d5984df93_0
              @x4
              x_157b99e815dc43d99415725267e9c452_2))
            ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(95,2-100,33)
            (Valid
             ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(95,2-100,33)
             (Prims.precedes
              U_zero
              U_zero
              (FStar.OrdSet.ordset @x2 @x3)
              (FStar.OrdSet.ordset
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_8ef5587a6264fd81b0d3cac747e5a773_1)
              @x1
              x_3963c708585e84be8cb36ae94c32dace_3))))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_12f23d9b65b31f9576927129bb306f2a @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_12f23d9b65b31f9576927129bb306f2a))
  :named refinement_interpretation_Tm_refine_12f23d9b65b31f9576927129bb306f2a))
; haseq for Tm_refine_12f23d9b65b31f9576927129bb306f2a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(89,14-100,33); use=FStar.OrdSet.fst(89,14-100,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_12f23d9b65b31f9576927129bb306f2a @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_12f23d9b65b31f9576927129bb306f2a @x0 @x1 @x2))))
    :qid haseqTm_refine_12f23d9b65b31f9576927129bb306f2a))
  :named haseqTm_refine_12f23d9b65b31f9576927129bb306f2a))
(declare-fun FStar.OrdSet.insert_ (Term Term Term Term) Term)

(declare-fun Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(90,20-93,80); use=FStar.OrdSet.fst(94,8-94,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617))
  :named refinement_kinding_Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(90,20-93,80); use=FStar.OrdSet.fst(94,8-94,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.OrdSet.ordset @x2 @x3))
      ;; def=FStar.OrdSet.fst(91,29-91,36); use=FStar.OrdSet.fst(94,8-94,15)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 (FStar.OrdSet.as_list @x2 @x3 @x1)))
      ;; def=FStar.OrdSet.fst(92,36-93,77); use=FStar.OrdSet.fst(94,8-94,15)
      (or
       ;; def=FStar.OrdSet.fst(92,37-92,53); use=FStar.OrdSet.fst(94,8-94,15)
       (= (FStar.OrdSet.head @x2 @x3 (FStar.OrdSet.as_list @x2 @x3 @x1)) @x4)
       ;; def=FStar.OrdSet.fst(93,36-93,76); use=FStar.OrdSet.fst(94,8-94,15)
       (and
        ;; def=FStar.OrdSet.fst(93,37-93,44); use=FStar.OrdSet.fst(94,8-94,15)
        (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 (FStar.OrdSet.as_list @x2 @x3 @x5)))
        ;; def=FStar.OrdSet.fst(93,48-93,75); use=FStar.OrdSet.fst(94,8-94,15)
        (=
         (FStar.OrdSet.head @x2 @x3 (FStar.OrdSet.as_list @x2 @x3 @x1))
         (FStar.OrdSet.head @x2 @x3 (FStar.OrdSet.as_list @x2 @x3 @x5)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617))
  :named refinement_interpretation_Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617))
; haseq for Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(90,20-93,80); use=FStar.OrdSet.fst(94,8-94,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_c2eeea8ff924bfdbee4bf4205b3fe617))
  :named haseqTm_refine_c2eeea8ff924bfdbee4bf4205b3fe617))
; x: a -> s: ordset a f {a << _ \/ a === _ /\ (f << f \/ f === f /\ (x << x \/ x === x /\ s << s))}   -> l:     ordset a f       { Cons? (as_list l) /\         (head (as_list l) = x \/ Cons? (as_list s) /\ head (as_list l) = head (as_list s)) }
(declare-fun Tm_arrow_caac1969644d23ac8b12b67594debee3 () Term)
; kinding_Tm_arrow_caac1969644d23ac8b12b67594debee3
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_caac1969644d23ac8b12b67594debee3 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_caac1969644d23ac8b12b67594debee3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(89,14-100,33); use=FStar.OrdSet.fst(89,14-100,33)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_caac1969644d23ac8b12b67594debee3)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_caac1969644d23ac8b12b67594debee3))
    :qid FStar.OrdSet_pre_typing_Tm_arrow_caac1969644d23ac8b12b67594debee3))
  :named FStar.OrdSet_pre_typing_Tm_arrow_caac1969644d23ac8b12b67594debee3))
; interpretation_Tm_arrow_caac1969644d23ac8b12b67594debee3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(89,14-100,33); use=FStar.OrdSet.fst(89,14-100,33)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_caac1969644d23ac8b12b67594debee3)
     (and
      ;; def=FStar.OrdSet.fst(89,14-100,33); use=FStar.OrdSet.fst(89,14-100,33)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (FStar.OrdSet.cmp @x1))
          (HasType @x3 @x1)
          (HasType @x4 (Tm_refine_12f23d9b65b31f9576927129bb306f2a @x1 @x2 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4)
          (Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617 @x1 @x2 @x3 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4))
        :qid FStar.OrdSet_interpretation_Tm_arrow_caac1969644d23ac8b12b67594debee3.1))
      (IsTotFun @x0)
      ;; def=FStar.OrdSet.fst(89,14-100,33); use=FStar.OrdSet.fst(89,14-100,33)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.OrdSet_interpretation_Tm_arrow_caac1969644d23ac8b12b67594debee3.2))
      ;; def=FStar.OrdSet.fst(89,14-100,33); use=FStar.OrdSet.fst(89,14-100,33)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 (FStar.OrdSet.cmp @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.OrdSet_interpretation_Tm_arrow_caac1969644d23ac8b12b67594debee3.3))
      ;; def=FStar.OrdSet.fst(89,14-100,33); use=FStar.OrdSet.fst(89,14-100,33)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 (FStar.OrdSet.cmp @x1)) (HasType @x3 @x1))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.OrdSet_interpretation_Tm_arrow_caac1969644d23ac8b12b67594debee3.4))))
    :pattern ((HasTypeZ @x0 Tm_arrow_caac1969644d23ac8b12b67594debee3))
    :qid FStar.OrdSet_interpretation_Tm_arrow_caac1969644d23ac8b12b67594debee3))
  :named FStar.OrdSet_interpretation_Tm_arrow_caac1969644d23ac8b12b67594debee3))
(declare-fun FStar.OrdSet.insert_@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(94,8-94,15); use=FStar.OrdSet.fst(94,8-94,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.OrdSet.insert_@tok @x0) @x1) @x2) @x3)
     (FStar.OrdSet.insert_ @x0 @x1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.OrdSet.insert_@tok @x0) @x1) @x2) @x3))
    :qid token_correspondence_FStar.OrdSet.insert_))
  :named token_correspondence_FStar.OrdSet.insert_))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(94,8-94,15); use=FStar.OrdSet.fst(94,8-94,15)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.OrdSet.insert_@tok Tm_arrow_caac1969644d23ac8b12b67594debee3))
     ;; def=FStar.OrdSet.fst(94,8-94,15); use=FStar.OrdSet.fst(94,8-94,15)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT FStar.OrdSet.insert_@tok @x1) @x2) @x3) @x4)
        (FStar.OrdSet.insert_ @x1 @x2 @x3 @x4))
       :pattern ((FStar.OrdSet.insert_ @x1 @x2 @x3 @x4))
       :qid function_token_typing_FStar.OrdSet.insert_.1)))
    :pattern ((ApplyTT @x0 FStar.OrdSet.insert_@tok))
    :qid function_token_typing_FStar.OrdSet.insert_))
  :named function_token_typing_FStar.OrdSet.insert_))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(94,8-94,15); use=FStar.OrdSet.fst(94,8-94,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 @x0)
      (HasType @x3 (Tm_refine_12f23d9b65b31f9576927129bb306f2a @x0 @x1 @x2)))
     (HasType
      (FStar.OrdSet.insert_ @x0 @x1 @x2 @x3)
      (Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617 @x0 @x1 @x2 @x3)))
    :pattern ((FStar.OrdSet.insert_ @x0 @x1 @x2 @x3))
    :qid typing_FStar.OrdSet.insert_))
  :named typing_FStar.OrdSet.insert_))
(declare-fun label_33 () Bool)
(declare-fun label_32 () Bool)
(declare-fun label_31 () Bool)
(declare-fun label_30 () Bool)
(declare-fun label_29 () Bool)
(declare-fun label_28 () Bool)
(declare-fun label_27 () Bool)
(declare-fun label_26 () Bool)
(declare-fun label_25 () Bool)
(declare-fun label_24 () Bool)
(declare-fun label_23 () Bool)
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
(declare-fun Tm_refine_a2f9f4621fc17827fb8b57ad86bd301a () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_a2f9f4621fc17827fb8b57ad86bd301a (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_a2f9f4621fc17827fb8b57ad86bd301a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fsti(64,56-67,2); use=FStar.OrdSet.fst(95,2-100,33)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_a2f9f4621fc17827fb8b57ad86bd301a)
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.OrdSet.fsti(65,2-65,12); use=FStar.OrdSet.fst(95,2-100,33)
      (BoxBool_proj_0
       (FStar.OrdSet.sorted
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_8ef5587a6264fd81b0d3cac747e5a773_1
        @x1))
      ;; def=FStar.OrdSet.fsti(66,2-66,42); use=FStar.OrdSet.fst(95,2-100,33)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
         ;; def=FStar.OrdSet.fsti(66,13-66,41); use=FStar.OrdSet.fst(95,2-100,33)
         (=
          (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x1)
          (FStar.OrdSet.mem
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_8ef5587a6264fd81b0d3cac747e5a773_1
           @x2
           x_3963c708585e84be8cb36ae94c32dace_3)))
        :qid refinement_interpretation_Tm_refine_a2f9f4621fc17827fb8b57ad86bd301a.1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_a2f9f4621fc17827fb8b57ad86bd301a))
    :qid refinement_interpretation_Tm_refine_a2f9f4621fc17827fb8b57ad86bd301a))
  :named refinement_interpretation_Tm_refine_a2f9f4621fc17827fb8b57ad86bd301a))
; haseq for Tm_refine_a2f9f4621fc17827fb8b57ad86bd301a
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_a2f9f4621fc17827fb8b57ad86bd301a))
   (Valid (Prims.hasEq U_zero (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
  :named haseqTm_refine_a2f9f4621fc17827fb8b57ad86bd301a))
(declare-fun Tm_refine_9f32b06a1bc5fa5e5f9d1e30ba8e264e (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fsti(64,56-67,2); use=FStar.OrdSet.fst(95,2-100,33)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_9f32b06a1bc5fa5e5f9d1e30ba8e264e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9f32b06a1bc5fa5e5f9d1e30ba8e264e @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9f32b06a1bc5fa5e5f9d1e30ba8e264e))
  :named refinement_kinding_Tm_refine_9f32b06a1bc5fa5e5f9d1e30ba8e264e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fsti(64,56-67,2); use=FStar.OrdSet.fst(95,2-100,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9f32b06a1bc5fa5e5f9d1e30ba8e264e @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.OrdSet.fsti(65,2-65,12); use=FStar.OrdSet.fst(95,2-100,33)
      (BoxBool_proj_0
       (FStar.OrdSet.sorted
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_8ef5587a6264fd81b0d3cac747e5a773_1
        @x1))
      ;; def=FStar.OrdSet.fsti(66,2-66,42); use=FStar.OrdSet.fst(95,2-100,33)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_9cd1733a5204f989dbb2f01d5984df93_0)
         ;; def=FStar.OrdSet.fsti(66,13-66,41); use=FStar.OrdSet.fst(95,2-100,33)
         (=
          (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x3 @x1)
          (FStar.OrdSet.mem
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_8ef5587a6264fd81b0d3cac747e5a773_1
           @x3
           @x2)))
        :qid refinement_interpretation_Tm_refine_9f32b06a1bc5fa5e5f9d1e30ba8e264e.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9f32b06a1bc5fa5e5f9d1e30ba8e264e @x2)))
    :qid refinement_interpretation_Tm_refine_9f32b06a1bc5fa5e5f9d1e30ba8e264e))
  :named refinement_interpretation_Tm_refine_9f32b06a1bc5fa5e5f9d1e30ba8e264e))
; haseq for Tm_refine_9f32b06a1bc5fa5e5f9d1e30ba8e264e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fsti(64,56-67,2); use=FStar.OrdSet.fst(95,2-100,33)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9f32b06a1bc5fa5e5f9d1e30ba8e264e @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9f32b06a1bc5fa5e5f9d1e30ba8e264e @x0))))
    :qid haseqTm_refine_9f32b06a1bc5fa5e5f9d1e30ba8e264e))
  :named haseqTm_refine_9f32b06a1bc5fa5e5f9d1e30ba8e264e))

(declare-fun Tm_refine_858fc236f3b44ed65866867688cba12a () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_858fc236f3b44ed65866867688cba12a (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_858fc236f3b44ed65866867688cba12a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(90,20-93,80); use=FStar.OrdSet.fst(95,2-100,33)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_858fc236f3b44ed65866867688cba12a)
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.OrdSet.ordset
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_8ef5587a6264fd81b0d3cac747e5a773_1))
      ;; def=FStar.OrdSet.fst(91,29-91,36); use=FStar.OrdSet.fst(95,2-100,33)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        x_9cd1733a5204f989dbb2f01d5984df93_0
        (FStar.OrdSet.as_list
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_8ef5587a6264fd81b0d3cac747e5a773_1
         @x1)))
      ;; def=FStar.OrdSet.fst(92,36-93,77); use=FStar.OrdSet.fst(95,2-100,33)
      (or
       ;; def=FStar.OrdSet.fst(92,37-92,53); use=FStar.OrdSet.fst(95,2-100,33)
       (=
        (FStar.OrdSet.head
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_8ef5587a6264fd81b0d3cac747e5a773_1
         (FStar.OrdSet.as_list
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_8ef5587a6264fd81b0d3cac747e5a773_1
          @x1))
        x_157b99e815dc43d99415725267e9c452_2)
       ;; def=FStar.OrdSet.fst(93,36-93,76); use=FStar.OrdSet.fst(95,2-100,33)
       (and
        ;; def=FStar.OrdSet.fst(93,37-93,44); use=FStar.OrdSet.fst(95,2-100,33)
        (BoxBool_proj_0
         (Prims.uu___is_Cons
          U_zero
          x_9cd1733a5204f989dbb2f01d5984df93_0
          (FStar.OrdSet.as_list
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_8ef5587a6264fd81b0d3cac747e5a773_1
           x_3963c708585e84be8cb36ae94c32dace_3)))
        ;; def=FStar.OrdSet.fst(93,48-93,75); use=FStar.OrdSet.fst(95,2-100,33)
        (=
         (FStar.OrdSet.head
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_8ef5587a6264fd81b0d3cac747e5a773_1
          (FStar.OrdSet.as_list
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_8ef5587a6264fd81b0d3cac747e5a773_1
           @x1))
         (FStar.OrdSet.head
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_8ef5587a6264fd81b0d3cac747e5a773_1
          (FStar.OrdSet.as_list
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_8ef5587a6264fd81b0d3cac747e5a773_1
           x_3963c708585e84be8cb36ae94c32dace_3)))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_858fc236f3b44ed65866867688cba12a))
    :qid refinement_interpretation_Tm_refine_858fc236f3b44ed65866867688cba12a))
  :named refinement_interpretation_Tm_refine_858fc236f3b44ed65866867688cba12a))
; haseq for Tm_refine_858fc236f3b44ed65866867688cba12a
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_858fc236f3b44ed65866867688cba12a))
   (Valid
    (Prims.hasEq
     U_zero
     (FStar.OrdSet.ordset x_9cd1733a5204f989dbb2f01d5984df93_0 x_8ef5587a6264fd81b0d3cac747e5a773_1))))
  :named haseqTm_refine_858fc236f3b44ed65866867688cba12a))








(declare-fun Tm_refine_20e3924bb7d04349125e814b36fc22eb (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(90,20-93,80); use=FStar.OrdSet.fst(95,2-100,33)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_20e3924bb7d04349125e814b36fc22eb @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_20e3924bb7d04349125e814b36fc22eb @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_20e3924bb7d04349125e814b36fc22eb))
  :named refinement_kinding_Tm_refine_20e3924bb7d04349125e814b36fc22eb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(90,20-93,80); use=FStar.OrdSet.fst(95,2-100,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_20e3924bb7d04349125e814b36fc22eb @x2))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.OrdSet.ordset
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_8ef5587a6264fd81b0d3cac747e5a773_1))
      ;; def=FStar.OrdSet.fst(91,29-91,36); use=FStar.OrdSet.fst(95,2-100,33)
      (BoxBool_proj_0
       (Prims.uu___is_Cons
        U_zero
        x_9cd1733a5204f989dbb2f01d5984df93_0
        (FStar.OrdSet.as_list
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_8ef5587a6264fd81b0d3cac747e5a773_1
         @x1)))
      ;; def=FStar.OrdSet.fst(92,36-93,77); use=FStar.OrdSet.fst(95,2-100,33)
      (or
       ;; def=FStar.OrdSet.fst(92,37-92,53); use=FStar.OrdSet.fst(95,2-100,33)
       (=
        (FStar.OrdSet.head
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_8ef5587a6264fd81b0d3cac747e5a773_1
         (FStar.OrdSet.as_list
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_8ef5587a6264fd81b0d3cac747e5a773_1
          @x1))
        x_157b99e815dc43d99415725267e9c452_2)
       ;; def=FStar.OrdSet.fst(93,36-93,76); use=FStar.OrdSet.fst(95,2-100,33)
       (and
        ;; def=FStar.OrdSet.fst(93,37-93,44); use=FStar.OrdSet.fst(95,2-100,33)
        (BoxBool_proj_0
         (Prims.uu___is_Cons
          U_zero
          x_9cd1733a5204f989dbb2f01d5984df93_0
          (FStar.OrdSet.as_list
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_8ef5587a6264fd81b0d3cac747e5a773_1
           @x2)))
        ;; def=FStar.OrdSet.fst(93,48-93,75); use=FStar.OrdSet.fst(95,2-100,33)
        (=
         (FStar.OrdSet.head
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_8ef5587a6264fd81b0d3cac747e5a773_1
          (FStar.OrdSet.as_list
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_8ef5587a6264fd81b0d3cac747e5a773_1
           @x1))
         (FStar.OrdSet.head
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_8ef5587a6264fd81b0d3cac747e5a773_1
          (FStar.OrdSet.as_list
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_8ef5587a6264fd81b0d3cac747e5a773_1
           @x2)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_20e3924bb7d04349125e814b36fc22eb @x2)))
    :qid refinement_interpretation_Tm_refine_20e3924bb7d04349125e814b36fc22eb))
  :named refinement_interpretation_Tm_refine_20e3924bb7d04349125e814b36fc22eb))
; haseq for Tm_refine_20e3924bb7d04349125e814b36fc22eb
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(90,20-93,80); use=FStar.OrdSet.fst(95,2-100,33)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_20e3924bb7d04349125e814b36fc22eb @x0)))
     (Valid
      (Prims.hasEq
       U_zero
       (FStar.OrdSet.ordset
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_8ef5587a6264fd81b0d3cac747e5a773_1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_20e3924bb7d04349125e814b36fc22eb @x0))))
    :qid haseqTm_refine_20e3924bb7d04349125e814b36fc22eb))
  :named haseqTm_refine_20e3924bb7d04349125e814b36fc22eb))




; Encoding query formula : (forall (l: FStar.OrdSet.ordset _ f)
;     (b:
;     l:
;     Prims.list _
;       { FStar.OrdSet.sorted f l /\
;         (forall (x: _). FStar.List.Tot.Base.mem x l = FStar.OrdSet.mem x s) }).
;     FStar.OrdSet.as_list s == b ==>
;     (forall (b:
;         l:
;         Prims.list _
;           { FStar.OrdSet.sorted f l /\
;             (forall (x: _). FStar.List.Tot.Base.mem x l = FStar.OrdSet.mem x l) }).
;         FStar.OrdSet.as_list l == b ==>
;         Cons? b ==>
;         (FStar.OrdSet.sorted f b /\
;           (forall (x: _). FStar.List.Tot.Base.mem x b = FStar.OrdSet.mem x l) ==>
;           FStar.OrdSet.sorted f b /\ b <> FStar.OrdSet.empty) /\
;         (~(FStar.OrdSet.head b = x) ==>
;           Cons? b ==>
;           (FStar.OrdSet.sorted f b /\
;             (forall (x: _). FStar.List.Tot.Base.mem x b = FStar.OrdSet.mem x l) ==>
;             FStar.OrdSet.sorted f b /\ b <> FStar.OrdSet.empty) /\
;           (forall (any_result:
;               l:
;               Prims.list _
;                 { FStar.OrdSet.sorted f l /\
;                   (forall (x: _). FStar.List.Tot.Base.mem x l = FStar.OrdSet.mem x l) }).
;               b == any_result ==>
;               (forall (any_result: _).
;                   FStar.OrdSet.head b == any_result ==>
;                   FStar.OrdSet.sorted f b /\
;                   (forall (x: _). FStar.List.Tot.Base.mem x b = FStar.OrdSet.mem x s) ==>
;                   FStar.OrdSet.sorted f b /\ b <> FStar.OrdSet.empty))))) /\
; (forall (k:
;     Prims.pure_post (l:
;         FStar.OrdSet.ordset _ f
;           { Cons? (FStar.OrdSet.as_list l) /\
;             (FStar.OrdSet.head (FStar.OrdSet.as_list l) = x \/
;               Cons? (FStar.OrdSet.as_list s) /\
;               FStar.OrdSet.head (FStar.OrdSet.as_list l) =
;               FStar.OrdSet.head (FStar.OrdSet.as_list s)) })).
;     (forall (x:
;         l:
;         FStar.OrdSet.ordset _ f
;           { Cons? (FStar.OrdSet.as_list l) /\
;             (FStar.OrdSet.head (FStar.OrdSet.as_list l) = x \/
;               Cons? (FStar.OrdSet.as_list s) /\
;               FStar.OrdSet.head (FStar.OrdSet.as_list l) =
;               FStar.OrdSet.head (FStar.OrdSet.as_list s)) }).
;         {:pattern Prims.guard_free (k x)}
;         k x) ==>
;     (~(Nil? s) /\ ~(Cons? s) ==> Prims.l_False) /\
;     (s == [] ==>
;       FStar.OrdSet.sorted f [x] /\
;       Cons? (FStar.OrdSet.as_list [x]) /\
;       (FStar.OrdSet.head (FStar.OrdSet.as_list [x]) = x \/
;         Cons? (FStar.OrdSet.as_list s) /\
;         FStar.OrdSet.head (FStar.OrdSet.as_list [x]) = FStar.OrdSet.head (FStar.OrdSet.as_list s))) /\
;     (~(Nil? s) ==>
;       (forall (b: _) (b: Prims.list _).
;           s == b :: b ==>
;           (forall (l: FStar.OrdSet.ordset _ f)
;               (b:
;               l:
;               Prims.list _
;                 { FStar.OrdSet.sorted f l /\
;                   (forall (x: _). FStar.List.Tot.Base.mem x l = FStar.OrdSet.mem x s) }).
;               FStar.OrdSet.as_list s == b ==>
;               (forall (b:
;                   l:
;                   Prims.list _
;                     { FStar.OrdSet.sorted f l /\
;                       (forall (x: _). FStar.List.Tot.Base.mem x l = FStar.OrdSet.mem x l) }).
;                   FStar.OrdSet.as_list l == b ==>
;                   Cons? b ==>
;                   (FStar.OrdSet.sorted f b /\
;                     (forall (x: _). FStar.List.Tot.Base.mem x b = FStar.OrdSet.mem x l) ==>
;                     FStar.OrdSet.sorted f b /\ b <> FStar.OrdSet.empty) /\
;                   (~(FStar.OrdSet.head b = x) ==>
;                     Cons? b ==>
;                     (FStar.OrdSet.sorted f b /\
;                       (forall (x: _). FStar.List.Tot.Base.mem x b = FStar.OrdSet.mem x l) ==>
;                       FStar.OrdSet.sorted f b /\ b <> FStar.OrdSet.empty) /\
;                     (forall (any_result:
;                         l:
;                         Prims.list _
;                           { FStar.OrdSet.sorted f l /\
;                             (forall (x: _). FStar.List.Tot.Base.mem x l = FStar.OrdSet.mem x l) }).
;                         b == any_result ==>
;                         (forall (any_result: _).
;                             FStar.OrdSet.head b == any_result ==>
;                             FStar.OrdSet.sorted f b /\
;                             (forall (x: _). FStar.List.Tot.Base.mem x b = FStar.OrdSet.mem x s) ==>
;                             FStar.OrdSet.sorted f b /\ b <> FStar.OrdSet.empty))))) /\
;           (forall (k:
;               Prims.pure_post (l:
;                   FStar.OrdSet.ordset _ f
;                     { Cons? (FStar.OrdSet.as_list l) /\
;                       (FStar.OrdSet.head (FStar.OrdSet.as_list l) = x \/
;                         Cons? (FStar.OrdSet.as_list s) /\
;                         FStar.OrdSet.head (FStar.OrdSet.as_list l) =
;                         FStar.OrdSet.head (FStar.OrdSet.as_list s)) })).
;               (forall (x:
;                   l:
;                   FStar.OrdSet.ordset _ f
;                     { Cons? (FStar.OrdSet.as_list l) /\
;                       (FStar.OrdSet.head (FStar.OrdSet.as_list l) = x \/
;                         Cons? (FStar.OrdSet.as_list s) /\
;                         FStar.OrdSet.head (FStar.OrdSet.as_list l) =
;                         FStar.OrdSet.head (FStar.OrdSet.as_list s)) }).
;                   {:pattern Prims.guard_free (k x)}
;                   k x) ==>
;               (x = b == true ==>
;                 FStar.OrdSet.sorted f (b :: b) /\
;                 Cons? (FStar.OrdSet.as_list (b :: b)) /\
;                 (FStar.OrdSet.head (FStar.OrdSet.as_list (b :: b)) = x \/
;                   Cons? (FStar.OrdSet.as_list s) /\
;                   FStar.OrdSet.head (FStar.OrdSet.as_list (b :: b)) =
;                   FStar.OrdSet.head (FStar.OrdSet.as_list s))) /\
;               (~(x = b = true) ==>
;                 (forall (b: Prims.bool).
;                     x = b == b ==>
;                     (forall (l: FStar.OrdSet.ordset _ f)
;                         (b:
;                         l:
;                         Prims.list _
;                           { FStar.OrdSet.sorted f l /\
;                             (forall (x: _). FStar.List.Tot.Base.mem x l = FStar.OrdSet.mem x s) }).
;                         FStar.OrdSet.as_list s == b ==>
;                         (forall (b:
;                             l:
;                             Prims.list _
;                               { FStar.OrdSet.sorted f l /\
;                                 (forall (x: _). FStar.List.Tot.Base.mem x l = FStar.OrdSet.mem x l)
;                               }).
;                             FStar.OrdSet.as_list l == b ==>
;                             Cons? b ==>
;                             (FStar.OrdSet.sorted f b /\
;                               (forall (x: _). FStar.List.Tot.Base.mem x b = FStar.OrdSet.mem x l) ==>
;                               FStar.OrdSet.sorted f b /\ b <> FStar.OrdSet.empty) /\
;                             (~(FStar.OrdSet.head b = x) ==>
;                               Cons? b ==>
;                               (FStar.OrdSet.sorted f b /\
;                                 (forall (x: _). FStar.List.Tot.Base.mem x b = FStar.OrdSet.mem x l) ==>
;                                 FStar.OrdSet.sorted f b /\ b <> FStar.OrdSet.empty) /\
;                               (forall (any_result:
;                                   l:
;                                   Prims.list _
;                                     { FStar.OrdSet.sorted f l /\
;                                       (forall (x: _).
;                                           FStar.List.Tot.Base.mem x l = FStar.OrdSet.mem x l) }).
;                                   b == any_result ==>
;                                   (forall (any_result: _).
;                                       FStar.OrdSet.head b == any_result ==>
;                                       FStar.OrdSet.sorted f b /\
;                                       (forall (x: _).
;                                           FStar.List.Tot.Base.mem x b = FStar.OrdSet.mem x s) ==>
;                                       FStar.OrdSet.sorted f b /\ b <> FStar.OrdSet.empty))))) /\
;                     (forall (k:
;                         Prims.pure_post (l:
;                             FStar.OrdSet.ordset _ f
;                               { Cons? (FStar.OrdSet.as_list l) /\
;                                 (FStar.OrdSet.head (FStar.OrdSet.as_list l) = x \/
;                                   Cons? (FStar.OrdSet.as_list s) /\
;                                   FStar.OrdSet.head (FStar.OrdSet.as_list l) =
;                                   FStar.OrdSet.head (FStar.OrdSet.as_list s)) })).
;                         (forall (x:
;                             l:
;                             FStar.OrdSet.ordset _ f
;                               { Cons? (FStar.OrdSet.as_list l) /\
;                                 (FStar.OrdSet.head (FStar.OrdSet.as_list l) = x \/
;                                   Cons? (FStar.OrdSet.as_list s) /\
;                                   FStar.OrdSet.head (FStar.OrdSet.as_list l) =
;                                   FStar.OrdSet.head (FStar.OrdSet.as_list s)) }).
;                             {:pattern Prims.guard_free (k x)}
;                             k x) ==>
;                         (f x b == true ==>
;                           FStar.OrdSet.sorted f (x :: b :: b) /\
;                           Cons? (FStar.OrdSet.as_list (x :: b :: b)) /\
;                           (FStar.OrdSet.head (FStar.OrdSet.as_list (x :: b :: b)) = x \/
;                             Cons? (FStar.OrdSet.as_list s) /\
;                             FStar.OrdSet.head (FStar.OrdSet.as_list (x :: b :: b)) =
;                             FStar.OrdSet.head (FStar.OrdSet.as_list s))) /\
;                         (~(f x b = true) ==>
;                           (forall (b: Prims.bool).
;                               f x b == b ==>
;                               FStar.OrdSet.sorted f b /\ (_ << _ \/ (f << f \/ (x << x \/ b << s))) /\
;                               (forall (any_result: Prims.list _).
;                                   b == any_result ==>
;                                   (forall (any_result:
;                                       l:
;                                       FStar.OrdSet.ordset _ f
;                                         { Cons? (FStar.OrdSet.as_list l) /\
;                                           (FStar.OrdSet.head (FStar.OrdSet.as_list l) = x \/
;                                             Cons? (FStar.OrdSet.as_list b) /\
;                                             FStar.OrdSet.head (FStar.OrdSet.as_list l) =
;                                             FStar.OrdSet.head (FStar.OrdSet.as_list b)) }).
;                                       FStar.OrdSet.insert' x b == any_result ==>
;                                       (forall (return_val:
;                                           l:
;                                           FStar.OrdSet.ordset _ f
;                                             { Cons? (FStar.OrdSet.as_list l) /\
;                                               (FStar.OrdSet.head (FStar.OrdSet.as_list l) = x \/
;                                                 Cons? (FStar.OrdSet.as_list b) /\
;                                                 FStar.OrdSet.head (FStar.OrdSet.as_list l) =
;                                                 FStar.OrdSet.head (FStar.OrdSet.as_list b)) }).
;                                           return_val == FStar.OrdSet.insert' x b ==>
;                                           FStar.OrdSet.insert' x b == return_val ==>
;                                           (forall (any_result: Prims.list _).
;                                               b :: FStar.OrdSet.insert' x b == any_result ==>
;                                               FStar.OrdSet.sorted f (b :: FStar.OrdSet.insert' x b) /\
;                                               Cons? (FStar.OrdSet.as_list (b ::
;                                                       FStar.OrdSet.insert' x b)) /\
;                                               (FStar.OrdSet.head (FStar.OrdSet.as_list (b ::
;                                                         FStar.OrdSet.insert' x b)) =
;                                                 x \/
;                                                 Cons? (FStar.OrdSet.as_list s) /\
;                                                 FStar.OrdSet.head (FStar.OrdSet.as_list (b ::
;                                                         FStar.OrdSet.insert' x b)) =
;                                                 FStar.OrdSet.head (FStar.OrdSet.as_list s)))))))))))
;           ))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec insert'’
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
   ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(95,2-100,33)
   (and
    ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(95,2-100,33)
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and
        (HasType
         @x0
         (FStar.OrdSet.ordset
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_8ef5587a6264fd81b0d3cac747e5a773_1))
        (HasType @x1 Tm_refine_a2f9f4621fc17827fb8b57ad86bd301a)
        ;; def=FStar.OrdSet.fst(90,40-90,53); use=FStar.OrdSet.fst(95,2-100,33)
        (=
         (FStar.OrdSet.as_list
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_8ef5587a6264fd81b0d3cac747e5a773_1
          x_3963c708585e84be8cb36ae94c32dace_3)
         @x1))
       ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(95,2-100,33)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Tm_refine_9f32b06a1bc5fa5e5f9d1e30ba8e264e @x0))
           ;; def=FStar.OrdSet.fst(90,61-90,74); use=FStar.OrdSet.fst(95,2-100,33)
           (=
            (FStar.OrdSet.as_list
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_8ef5587a6264fd81b0d3cac747e5a773_1
             @x0)
            @x2)
           ;; def=FStar.OrdSet.fst(91,29-91,36); use=FStar.OrdSet.fst(95,2-100,33)
           (BoxBool_proj_0 (Prims.uu___is_Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(95,2-100,33)
          (and
           (implies
            ;; def=FStar.OrdSet.fsti(65,2-66,42); use=FStar.OrdSet.fst(95,2-100,33)
            (and
             ;; def=FStar.OrdSet.fsti(65,2-65,12); use=FStar.OrdSet.fst(95,2-100,33)
             (BoxBool_proj_0
              (FStar.OrdSet.sorted
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_8ef5587a6264fd81b0d3cac747e5a773_1
               @x2))
             ;; def=FStar.OrdSet.fsti(66,2-66,42); use=FStar.OrdSet.fst(95,2-100,33)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 x_9cd1733a5204f989dbb2f01d5984df93_0)
                ;; def=FStar.OrdSet.fsti(66,13-66,41); use=FStar.OrdSet.fst(95,2-100,33)
                (=
                 (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x3 @x2)
                 (FStar.OrdSet.mem
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_8ef5587a6264fd81b0d3cac747e5a773_1
                  @x3
                  @x0)))
               :qid @query.2)))
            ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(95,2-100,33)
            (and
             ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(92,48-92,49)
             (or
              label_1
              ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(95,2-100,33)
              (BoxBool_proj_0
               (FStar.OrdSet.sorted
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_8ef5587a6264fd81b0d3cac747e5a773_1
                @x2)))
             ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(92,48-92,49)
             (or
              label_2
              ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(95,2-100,33)
              (not
               (=
                @x2
                (FStar.OrdSet.empty
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_8ef5587a6264fd81b0d3cac747e5a773_1))))))
           (implies
            ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(95,2-100,33)
            (and
             ;; def=FStar.OrdSet.fst(92,37-92,53); use=FStar.OrdSet.fst(95,2-100,33)
             (not
              ;; def=FStar.OrdSet.fst(92,37-92,53); use=FStar.OrdSet.fst(95,2-100,33)
              (=
               (FStar.OrdSet.head
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_8ef5587a6264fd81b0d3cac747e5a773_1
                @x2)
               x_157b99e815dc43d99415725267e9c452_2))
             ;; def=FStar.OrdSet.fst(93,37-93,44); use=FStar.OrdSet.fst(95,2-100,33)
             (BoxBool_proj_0 (Prims.uu___is_Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(95,2-100,33)
            (and
             (implies
              ;; def=FStar.OrdSet.fsti(65,2-66,42); use=FStar.OrdSet.fst(95,2-100,33)
              (and
               ;; def=FStar.OrdSet.fsti(65,2-65,12); use=FStar.OrdSet.fst(95,2-100,33)
               (BoxBool_proj_0
                (FStar.OrdSet.sorted
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_8ef5587a6264fd81b0d3cac747e5a773_1
                 @x2))
               ;; def=FStar.OrdSet.fsti(66,2-66,42); use=FStar.OrdSet.fst(95,2-100,33)
               (forall ((@x3 Term))
                (! (implies
                  (HasType @x3 x_9cd1733a5204f989dbb2f01d5984df93_0)
                  ;; def=FStar.OrdSet.fsti(66,13-66,41); use=FStar.OrdSet.fst(95,2-100,33)
                  (=
                   (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x3 @x2)
                   (FStar.OrdSet.mem
                    x_9cd1733a5204f989dbb2f01d5984df93_0
                    x_8ef5587a6264fd81b0d3cac747e5a773_1
                    @x3
                    @x0)))
                 :qid @query.3)))
              ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(95,2-100,33)
              (and
               ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(93,59-93,60)
               (or
                label_3
                ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(95,2-100,33)
                (BoxBool_proj_0
                 (FStar.OrdSet.sorted
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_8ef5587a6264fd81b0d3cac747e5a773_1
                  @x2)))
               ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(93,59-93,60)
               (or
                label_4
                ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(95,2-100,33)
                (not
                 (=
                  @x2
                  (FStar.OrdSet.empty
                   x_9cd1733a5204f989dbb2f01d5984df93_0
                   x_8ef5587a6264fd81b0d3cac747e5a773_1))))))
             ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(95,2-100,33)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (Tm_refine_9f32b06a1bc5fa5e5f9d1e30ba8e264e @x0))
                 ;; def=FStar.OrdSet.fsti(40,33-40,34); use=FStar.OrdSet.fst(95,2-100,33)
                 (= @x2 @x3))
                ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(95,2-100,33)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 x_9cd1733a5204f989dbb2f01d5984df93_0)
                    ;; def=FStar.OrdSet.fst(94,8-94,15); use=FStar.OrdSet.fst(95,2-100,33)
                    (=
                     (FStar.OrdSet.head
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_8ef5587a6264fd81b0d3cac747e5a773_1
                      @x2)
                     @x4)
                    ;; def=FStar.OrdSet.fsti(65,2-65,12); use=FStar.OrdSet.fst(95,2-100,33)
                    (BoxBool_proj_0
                     (FStar.OrdSet.sorted
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_8ef5587a6264fd81b0d3cac747e5a773_1
                      @x1))
                    ;; def=FStar.OrdSet.fsti(66,2-66,42); use=FStar.OrdSet.fst(95,2-100,33)
                    (forall ((@x5 Term))
                     (! (implies
                       (HasType @x5 x_9cd1733a5204f989dbb2f01d5984df93_0)
                       ;; def=FStar.OrdSet.fsti(66,13-66,41); use=FStar.OrdSet.fst(95,2-100,33)
                       (=
                        (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x5 @x1)
                        (FStar.OrdSet.mem
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         x_8ef5587a6264fd81b0d3cac747e5a773_1
                         @x5
                         x_3963c708585e84be8cb36ae94c32dace_3)))
                      :qid @query.6)))
                   ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(95,2-100,33)
                   (and
                    ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(93,74-93,75)
                    (or
                     label_5
                     ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(95,2-100,33)
                     (BoxBool_proj_0
                      (FStar.OrdSet.sorted
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_8ef5587a6264fd81b0d3cac747e5a773_1
                       @x1)))
                    ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(93,74-93,75)
                    (or
                     label_6
                     ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(95,2-100,33)
                     (not
                      (=
                       @x1
                       (FStar.OrdSet.empty
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        x_8ef5587a6264fd81b0d3cac747e5a773_1))))))
                  :qid @query.5)))
               :qid @query.4))))))
         :qid @query.1)))
      :qid @query))
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Tm_refine_858fc236f3b44ed65866867688cba12a))
        ;; def=Prims.fst(368,29-368,90); use=FStar.OrdSet.fst(95,2-100,33)
        (forall ((@x1 Term))
         (! ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(95,2-100,33)
          (Valid
           ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(95,2-100,33)
           (ApplyTT @x0 @x1))
          :pattern ((ApplyTT @x0 @x1))
          :qid @query.8)))
       ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(95,2-100,33)
       (and
        (implies
         ;; def=FStar.OrdSet.fst(94,24-94,25); use=FStar.OrdSet.fst(95,8-95,9)
         (and
          ;; def=FStar.OrdSet.fst(94,24-94,25); use=FStar.OrdSet.fst(95,8-95,9)
          (not
           ;; def=FStar.OrdSet.fst(94,24-94,25); use=FStar.OrdSet.fst(95,8-95,9)
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_3963c708585e84be8cb36ae94c32dace_3)))
          ;; def=FStar.OrdSet.fst(94,24-94,25); use=FStar.OrdSet.fst(95,8-95,9)
          (not
           ;; def=FStar.OrdSet.fst(94,24-94,25); use=FStar.OrdSet.fst(95,8-95,9)
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_3963c708585e84be8cb36ae94c32dace_3))))
         label_7)
        (implies
         ;; def=FStar.OrdSet.fst(94,24-96,6); use=FStar.OrdSet.fst(95,8-96,6)
         (=
          x_3963c708585e84be8cb36ae94c32dace_3
          (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
         ;; def=FStar.OrdSet.fst(19,29-93,78); use=FStar.OrdSet.fst(96,14-96,17)
         (and
          ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(96,14-96,17)
          (or
           label_8
           ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(96,14-96,17)
           (BoxBool_proj_0
            (FStar.OrdSet.sorted
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_8ef5587a6264fd81b0d3cac747e5a773_1
             (Prims.Cons
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_157b99e815dc43d99415725267e9c452_2
              (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))))
          ;; def=FStar.OrdSet.fst(91,29-91,36); use=FStar.OrdSet.fst(96,14-96,17)
          (or
           label_9
           ;; def=FStar.OrdSet.fst(91,29-91,36); use=FStar.OrdSet.fst(96,14-96,17)
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             U_zero
             x_9cd1733a5204f989dbb2f01d5984df93_0
             (FStar.OrdSet.as_list
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_8ef5587a6264fd81b0d3cac747e5a773_1
              (Prims.Cons
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_157b99e815dc43d99415725267e9c452_2
               (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))))
          ;; def=FStar.OrdSet.fst(92,36-93,77); use=FStar.OrdSet.fst(96,14-96,17)
          (or
           label_10
           ;; def=FStar.OrdSet.fst(92,37-92,53); use=FStar.OrdSet.fst(96,14-96,17)
           (=
            (FStar.OrdSet.head
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_8ef5587a6264fd81b0d3cac747e5a773_1
             (FStar.OrdSet.as_list
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_8ef5587a6264fd81b0d3cac747e5a773_1
              (Prims.Cons
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_157b99e815dc43d99415725267e9c452_2
               (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
            x_157b99e815dc43d99415725267e9c452_2)
           ;; def=FStar.OrdSet.fst(93,36-93,76); use=FStar.OrdSet.fst(96,14-96,17)
           (and
            ;; def=FStar.OrdSet.fst(93,37-93,44); use=FStar.OrdSet.fst(96,14-96,17)
            (BoxBool_proj_0
             (Prims.uu___is_Cons
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              (FStar.OrdSet.as_list
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_8ef5587a6264fd81b0d3cac747e5a773_1
               x_3963c708585e84be8cb36ae94c32dace_3)))
            ;; def=FStar.OrdSet.fst(93,48-93,75); use=FStar.OrdSet.fst(96,14-96,17)
            (=
             (FStar.OrdSet.head
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_8ef5587a6264fd81b0d3cac747e5a773_1
              (FStar.OrdSet.as_list
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_8ef5587a6264fd81b0d3cac747e5a773_1
               (Prims.Cons
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_157b99e815dc43d99415725267e9c452_2
                (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
             (FStar.OrdSet.head
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_8ef5587a6264fd81b0d3cac747e5a773_1
              (FStar.OrdSet.as_list
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_8ef5587a6264fd81b0d3cac747e5a773_1
               x_3963c708585e84be8cb36ae94c32dace_3)))))))
        (implies
         ;; def=Prims.fst(355,19-355,21); use=FStar.OrdSet.fst(95,2-100,33)
         (not
          ;; def=FStar.OrdSet.fst(94,24-94,25); use=FStar.OrdSet.fst(95,8-95,9)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_3963c708585e84be8cb36ae94c32dace_3)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(95,2-100,33)
         (forall ((@x1 Term))
          (! (implies
            (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
            ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(95,2-100,33)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                ;; def=FStar.OrdSet.fst(94,24-97,10); use=FStar.OrdSet.fst(95,8-97,10)
                (=
                 x_3963c708585e84be8cb36ae94c32dace_3
                 (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2)))
               ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(95,2-100,33)
               (and
                ;; def=FStar.OrdSet.fst(98,4-100,33); use=FStar.OrdSet.fst(98,4-100,33)
                (forall ((@x3 Term) (@x4 Term))
                 (! (implies
                   (and
                    (HasType
                     @x3
                     (FStar.OrdSet.ordset
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_8ef5587a6264fd81b0d3cac747e5a773_1))
                    (HasType @x4 Tm_refine_a2f9f4621fc17827fb8b57ad86bd301a)
                    ;; def=FStar.OrdSet.fst(90,40-90,53); use=FStar.OrdSet.fst(98,4-100,33)
                    (=
                     (FStar.OrdSet.as_list
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_8ef5587a6264fd81b0d3cac747e5a773_1
                      x_3963c708585e84be8cb36ae94c32dace_3)
                     @x4))
                   ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(98,4-100,33)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 (Tm_refine_9f32b06a1bc5fa5e5f9d1e30ba8e264e @x3))
                       ;; def=FStar.OrdSet.fst(90,61-90,74); use=FStar.OrdSet.fst(98,4-100,33)
                       (=
                        (FStar.OrdSet.as_list
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         x_8ef5587a6264fd81b0d3cac747e5a773_1
                         @x3)
                        @x5)
                       ;; def=FStar.OrdSet.fst(91,29-91,36); use=FStar.OrdSet.fst(98,4-100,33)
                       (BoxBool_proj_0
                        (Prims.uu___is_Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x5)))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(98,4-100,33)
                      (and
                       (implies
                        ;; def=FStar.OrdSet.fsti(65,2-66,42); use=FStar.OrdSet.fst(98,4-100,33)
                        (and
                         ;; def=FStar.OrdSet.fsti(65,2-65,12); use=FStar.OrdSet.fst(98,4-100,33)
                         (BoxBool_proj_0
                          (FStar.OrdSet.sorted
                           x_9cd1733a5204f989dbb2f01d5984df93_0
                           x_8ef5587a6264fd81b0d3cac747e5a773_1
                           @x5))
                         ;; def=FStar.OrdSet.fsti(66,2-66,42); use=FStar.OrdSet.fst(98,4-100,33)
                         (forall ((@x6 Term))
                          (! (implies
                            (HasType @x6 x_9cd1733a5204f989dbb2f01d5984df93_0)
                            ;; def=FStar.OrdSet.fsti(66,13-66,41); use=FStar.OrdSet.fst(98,4-100,33)
                            (=
                             (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x6 @x5)
                             (FStar.OrdSet.mem
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              x_8ef5587a6264fd81b0d3cac747e5a773_1
                              @x6
                              @x3)))
                           :qid @query.13)))
                        ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(98,4-100,33)
                        (and
                         ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(92,48-92,49)
                         (or
                          label_11
                          ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(98,4-100,33)
                          (BoxBool_proj_0
                           (FStar.OrdSet.sorted
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            x_8ef5587a6264fd81b0d3cac747e5a773_1
                            @x5)))
                         ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(92,48-92,49)
                         (or
                          label_12
                          ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(98,4-100,33)
                          (not
                           (=
                            @x5
                            (FStar.OrdSet.empty
                             x_9cd1733a5204f989dbb2f01d5984df93_0
                             x_8ef5587a6264fd81b0d3cac747e5a773_1))))))
                       (implies
                        ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(98,4-100,33)
                        (and
                         ;; def=FStar.OrdSet.fst(92,37-92,53); use=FStar.OrdSet.fst(98,4-100,33)
                         (not
                          ;; def=FStar.OrdSet.fst(92,37-92,53); use=FStar.OrdSet.fst(98,4-100,33)
                          (=
                           (FStar.OrdSet.head
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            x_8ef5587a6264fd81b0d3cac747e5a773_1
                            @x5)
                           x_157b99e815dc43d99415725267e9c452_2))
                         ;; def=FStar.OrdSet.fst(93,37-93,44); use=FStar.OrdSet.fst(98,4-100,33)
                         (BoxBool_proj_0
                          (Prims.uu___is_Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x4)))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(98,4-100,33)
                        (and
                         (implies
                          ;; def=FStar.OrdSet.fsti(65,2-66,42); use=FStar.OrdSet.fst(98,4-100,33)
                          (and
                           ;; def=FStar.OrdSet.fsti(65,2-65,12); use=FStar.OrdSet.fst(98,4-100,33)
                           (BoxBool_proj_0
                            (FStar.OrdSet.sorted
                             x_9cd1733a5204f989dbb2f01d5984df93_0
                             x_8ef5587a6264fd81b0d3cac747e5a773_1
                             @x5))
                           ;; def=FStar.OrdSet.fsti(66,2-66,42); use=FStar.OrdSet.fst(98,4-100,33)
                           (forall ((@x6 Term))
                            (! (implies
                              (HasType @x6 x_9cd1733a5204f989dbb2f01d5984df93_0)
                              ;; def=FStar.OrdSet.fsti(66,13-66,41); use=FStar.OrdSet.fst(98,4-100,33)
                              (=
                               (FStar.List.Tot.Base.mem x_9cd1733a5204f989dbb2f01d5984df93_0 @x6 @x5)
                               (FStar.OrdSet.mem
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                x_8ef5587a6264fd81b0d3cac747e5a773_1
                                @x6
                                @x3)))
                             :qid @query.14)))
                          ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(98,4-100,33)
                          (and
                           ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(93,59-93,60)
                           (or
                            label_13
                            ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(98,4-100,33)
                            (BoxBool_proj_0
                             (FStar.OrdSet.sorted
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              x_8ef5587a6264fd81b0d3cac747e5a773_1
                              @x5)))
                           ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(93,59-93,60)
                           (or
                            label_14
                            ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(98,4-100,33)
                            (not
                             (=
                              @x5
                              (FStar.OrdSet.empty
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               x_8ef5587a6264fd81b0d3cac747e5a773_1))))))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(98,4-100,33)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 (Tm_refine_9f32b06a1bc5fa5e5f9d1e30ba8e264e @x3))
                             ;; def=FStar.OrdSet.fsti(40,33-40,34); use=FStar.OrdSet.fst(98,4-100,33)
                             (= @x5 @x6))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(98,4-100,33)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                ;; def=FStar.OrdSet.fst(94,8-94,15); use=FStar.OrdSet.fst(98,4-100,33)
                                (=
                                 (FStar.OrdSet.head
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_8ef5587a6264fd81b0d3cac747e5a773_1
                                  @x5)
                                 @x7)
                                ;; def=FStar.OrdSet.fsti(65,2-65,12); use=FStar.OrdSet.fst(98,4-100,33)
                                (BoxBool_proj_0
                                 (FStar.OrdSet.sorted
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_8ef5587a6264fd81b0d3cac747e5a773_1
                                  @x4))
                                ;; def=FStar.OrdSet.fsti(66,2-66,42); use=FStar.OrdSet.fst(98,4-100,33)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (HasType @x8 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                   ;; def=FStar.OrdSet.fsti(66,13-66,41); use=FStar.OrdSet.fst(98,4-100,33)
                                   (=
                                    (FStar.List.Tot.Base.mem
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     @x8
                                     @x4)
                                    (FStar.OrdSet.mem
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_8ef5587a6264fd81b0d3cac747e5a773_1
                                     @x8
                                     x_3963c708585e84be8cb36ae94c32dace_3)))
                                  :qid @query.17)))
                               ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(98,4-100,33)
                               (and
                                ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(93,74-93,75)
                                (or
                                 label_15
                                 ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(98,4-100,33)
                                 (BoxBool_proj_0
                                  (FStar.OrdSet.sorted
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_8ef5587a6264fd81b0d3cac747e5a773_1
                                   @x4)))
                                ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(93,74-93,75)
                                (or
                                 label_16
                                 ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(98,4-100,33)
                                 (not
                                  (=
                                   @x4
                                   (FStar.OrdSet.empty
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_8ef5587a6264fd81b0d3cac747e5a773_1))))))
                              :qid @query.16)))
                           :qid @query.15))))))
                     :qid @query.12)))
                  :qid @query.11))
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 (Prims.pure_post U_zero Tm_refine_858fc236f3b44ed65866867688cba12a))
                    ;; def=Prims.fst(368,29-368,90); use=FStar.OrdSet.fst(95,2-100,33)
                    (forall ((@x4 Term))
                     (! ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(95,2-100,33)
                      (Valid
                       ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(95,2-100,33)
                       (ApplyTT @x3 @x4))
                      :pattern ((ApplyTT @x3 @x4))
                      :qid @query.19)))
                   ;; def=Prims.fst(355,2-355,39); use=FStar.OrdSet.fst(95,2-100,33)
                   (and
                    (implies
                     ;; def=FStar.OrdSet.fst(98,7-98,13); use=FStar.OrdSet.fst(98,7-98,13)
                     (=
                      (Prims.op_Equality
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_157b99e815dc43d99415725267e9c452_2
                       @x1)
                      (BoxBool true))
                     ;; def=FStar.OrdSet.fst(19,29-93,78); use=FStar.OrdSet.fst(98,19-98,25)
                     (and
                      ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(98,19-98,25)
                      (or
                       label_17
                       ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(98,19-98,25)
                       (BoxBool_proj_0
                        (FStar.OrdSet.sorted
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         x_8ef5587a6264fd81b0d3cac747e5a773_1
                         (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2))))
                      ;; def=FStar.OrdSet.fst(91,29-91,36); use=FStar.OrdSet.fst(98,19-98,25)
                      (or
                       label_18
                       ;; def=FStar.OrdSet.fst(91,29-91,36); use=FStar.OrdSet.fst(98,19-98,25)
                       (BoxBool_proj_0
                        (Prims.uu___is_Cons
                         U_zero
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         (FStar.OrdSet.as_list
                          x_9cd1733a5204f989dbb2f01d5984df93_0
                          x_8ef5587a6264fd81b0d3cac747e5a773_1
                          (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2)))))
                      ;; def=FStar.OrdSet.fst(92,36-93,77); use=FStar.OrdSet.fst(98,19-98,25)
                      (or
                       label_19
                       ;; def=FStar.OrdSet.fst(92,37-92,53); use=FStar.OrdSet.fst(98,19-98,25)
                       (=
                        (FStar.OrdSet.head
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         x_8ef5587a6264fd81b0d3cac747e5a773_1
                         (FStar.OrdSet.as_list
                          x_9cd1733a5204f989dbb2f01d5984df93_0
                          x_8ef5587a6264fd81b0d3cac747e5a773_1
                          (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2)))
                        x_157b99e815dc43d99415725267e9c452_2)
                       ;; def=FStar.OrdSet.fst(93,36-93,76); use=FStar.OrdSet.fst(98,19-98,25)
                       (and
                        ;; def=FStar.OrdSet.fst(93,37-93,44); use=FStar.OrdSet.fst(98,19-98,25)
                        (BoxBool_proj_0
                         (Prims.uu___is_Cons
                          U_zero
                          x_9cd1733a5204f989dbb2f01d5984df93_0
                          (FStar.OrdSet.as_list
                           x_9cd1733a5204f989dbb2f01d5984df93_0
                           x_8ef5587a6264fd81b0d3cac747e5a773_1
                           x_3963c708585e84be8cb36ae94c32dace_3)))
                        ;; def=FStar.OrdSet.fst(93,48-93,75); use=FStar.OrdSet.fst(98,19-98,25)
                        (=
                         (FStar.OrdSet.head
                          x_9cd1733a5204f989dbb2f01d5984df93_0
                          x_8ef5587a6264fd81b0d3cac747e5a773_1
                          (FStar.OrdSet.as_list
                           x_9cd1733a5204f989dbb2f01d5984df93_0
                           x_8ef5587a6264fd81b0d3cac747e5a773_1
                           (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2)))
                         (FStar.OrdSet.head
                          x_9cd1733a5204f989dbb2f01d5984df93_0
                          x_8ef5587a6264fd81b0d3cac747e5a773_1
                          (FStar.OrdSet.as_list
                           x_9cd1733a5204f989dbb2f01d5984df93_0
                           x_8ef5587a6264fd81b0d3cac747e5a773_1
                           x_3963c708585e84be8cb36ae94c32dace_3)))))))
                    (implies
                     ;; def=Prims.fst(355,19-355,21); use=FStar.OrdSet.fst(95,2-100,33)
                     (not
                      ;; def=FStar.OrdSet.fst(98,7-98,13); use=FStar.OrdSet.fst(98,7-98,13)
                      (=
                       (Prims.op_Equality
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        x_157b99e815dc43d99415725267e9c452_2
                        @x1)
                       (BoxBool true)))
                     ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(95,2-100,33)
                     (forall ((@x4 Term))
                      (! (implies
                        (and
                         (HasType @x4 Prims.bool)
                         ;; def=FStar.OrdSet.fst(98,7-100,33); use=FStar.OrdSet.fst(98,7-100,33)
                         (=
                          (Prims.op_Equality
                           x_9cd1733a5204f989dbb2f01d5984df93_0
                           x_157b99e815dc43d99415725267e9c452_2
                           @x1)
                          @x4))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(95,2-100,33)
                        (and
                         ;; def=FStar.OrdSet.fst(99,9-100,33); use=FStar.OrdSet.fst(99,9-100,33)
                         (forall ((@x5 Term) (@x6 Term))
                          (! (implies
                            (and
                             (HasType
                              @x5
                              (FStar.OrdSet.ordset
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               x_8ef5587a6264fd81b0d3cac747e5a773_1))
                             (HasType @x6 Tm_refine_a2f9f4621fc17827fb8b57ad86bd301a)
                             ;; def=FStar.OrdSet.fst(90,40-90,53); use=FStar.OrdSet.fst(99,9-100,33)
                             (=
                              (FStar.OrdSet.as_list
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               x_8ef5587a6264fd81b0d3cac747e5a773_1
                               x_3963c708585e84be8cb36ae94c32dace_3)
                              @x6))
                            ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(99,9-100,33)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 (Tm_refine_9f32b06a1bc5fa5e5f9d1e30ba8e264e @x5))
                                ;; def=FStar.OrdSet.fst(90,61-90,74); use=FStar.OrdSet.fst(99,9-100,33)
                                (=
                                 (FStar.OrdSet.as_list
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_8ef5587a6264fd81b0d3cac747e5a773_1
                                  @x5)
                                 @x7)
                                ;; def=FStar.OrdSet.fst(91,29-91,36); use=FStar.OrdSet.fst(99,9-100,33)
                                (BoxBool_proj_0
                                 (Prims.uu___is_Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x7)))
                               ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(99,9-100,33)
                               (and
                                (implies
                                 ;; def=FStar.OrdSet.fsti(65,2-66,42); use=FStar.OrdSet.fst(99,9-100,33)
                                 (and
                                  ;; def=FStar.OrdSet.fsti(65,2-65,12); use=FStar.OrdSet.fst(99,9-100,33)
                                  (BoxBool_proj_0
                                   (FStar.OrdSet.sorted
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_8ef5587a6264fd81b0d3cac747e5a773_1
                                    @x7))
                                  ;; def=FStar.OrdSet.fsti(66,2-66,42); use=FStar.OrdSet.fst(99,9-100,33)
                                  (forall ((@x8 Term))
                                   (! (implies
                                     (HasType @x8 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                     ;; def=FStar.OrdSet.fsti(66,13-66,41); use=FStar.OrdSet.fst(99,9-100,33)
                                     (=
                                      (FStar.List.Tot.Base.mem
                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                       @x8
                                       @x7)
                                      (FStar.OrdSet.mem
                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                       x_8ef5587a6264fd81b0d3cac747e5a773_1
                                       @x8
                                       @x5)))
                                    :qid @query.23)))
                                 ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(99,9-100,33)
                                 (and
                                  ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(92,48-92,49)
                                  (or
                                   label_20
                                   ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(99,9-100,33)
                                   (BoxBool_proj_0
                                    (FStar.OrdSet.sorted
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_8ef5587a6264fd81b0d3cac747e5a773_1
                                     @x7)))
                                  ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(92,48-92,49)
                                  (or
                                   label_21
                                   ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(99,9-100,33)
                                   (not
                                    (=
                                     @x7
                                     (FStar.OrdSet.empty
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      x_8ef5587a6264fd81b0d3cac747e5a773_1))))))
                                (implies
                                 ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(99,9-100,33)
                                 (and
                                  ;; def=FStar.OrdSet.fst(92,37-92,53); use=FStar.OrdSet.fst(99,9-100,33)
                                  (not
                                   ;; def=FStar.OrdSet.fst(92,37-92,53); use=FStar.OrdSet.fst(99,9-100,33)
                                   (=
                                    (FStar.OrdSet.head
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_8ef5587a6264fd81b0d3cac747e5a773_1
                                     @x7)
                                    x_157b99e815dc43d99415725267e9c452_2))
                                  ;; def=FStar.OrdSet.fst(93,37-93,44); use=FStar.OrdSet.fst(99,9-100,33)
                                  (BoxBool_proj_0
                                   (Prims.uu___is_Cons
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    @x6)))
                                 ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(99,9-100,33)
                                 (and
                                  (implies
                                   ;; def=FStar.OrdSet.fsti(65,2-66,42); use=FStar.OrdSet.fst(99,9-100,33)
                                   (and
                                    ;; def=FStar.OrdSet.fsti(65,2-65,12); use=FStar.OrdSet.fst(99,9-100,33)
                                    (BoxBool_proj_0
                                     (FStar.OrdSet.sorted
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      x_8ef5587a6264fd81b0d3cac747e5a773_1
                                      @x7))
                                    ;; def=FStar.OrdSet.fsti(66,2-66,42); use=FStar.OrdSet.fst(99,9-100,33)
                                    (forall ((@x8 Term))
                                     (! (implies
                                       (HasType @x8 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                       ;; def=FStar.OrdSet.fsti(66,13-66,41); use=FStar.OrdSet.fst(99,9-100,33)
                                       (=
                                        (FStar.List.Tot.Base.mem
                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                         @x8
                                         @x7)
                                        (FStar.OrdSet.mem
                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                         x_8ef5587a6264fd81b0d3cac747e5a773_1
                                         @x8
                                         @x5)))
                                      :qid @query.24)))
                                   ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(99,9-100,33)
                                   (and
                                    ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(93,59-93,60)
                                    (or
                                     label_22
                                     ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(99,9-100,33)
                                     (BoxBool_proj_0
                                      (FStar.OrdSet.sorted
                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                       x_8ef5587a6264fd81b0d3cac747e5a773_1
                                       @x7)))
                                    ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(93,59-93,60)
                                    (or
                                     label_23
                                     ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(99,9-100,33)
                                     (not
                                      (=
                                       @x7
                                       (FStar.OrdSet.empty
                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                        x_8ef5587a6264fd81b0d3cac747e5a773_1))))))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(99,9-100,33)
                                  (forall ((@x8 Term))
                                   (! (implies
                                     (and
                                      (HasType @x8 (Tm_refine_9f32b06a1bc5fa5e5f9d1e30ba8e264e @x5))
                                      ;; def=FStar.OrdSet.fsti(40,33-40,34); use=FStar.OrdSet.fst(99,9-100,33)
                                      (= @x7 @x8))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(99,9-100,33)
                                     (forall ((@x9 Term))
                                      (! (implies
                                        (and
                                         (HasType @x9 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                         ;; def=FStar.OrdSet.fst(94,8-94,15); use=FStar.OrdSet.fst(99,9-100,33)
                                         (=
                                          (FStar.OrdSet.head
                                           x_9cd1733a5204f989dbb2f01d5984df93_0
                                           x_8ef5587a6264fd81b0d3cac747e5a773_1
                                           @x7)
                                          @x9)
                                         ;; def=FStar.OrdSet.fsti(65,2-65,12); use=FStar.OrdSet.fst(99,9-100,33)
                                         (BoxBool_proj_0
                                          (FStar.OrdSet.sorted
                                           x_9cd1733a5204f989dbb2f01d5984df93_0
                                           x_8ef5587a6264fd81b0d3cac747e5a773_1
                                           @x6))
                                         ;; def=FStar.OrdSet.fsti(66,2-66,42); use=FStar.OrdSet.fst(99,9-100,33)
                                         (forall ((@x10 Term))
                                          (! (implies
                                            (HasType @x10 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                            ;; def=FStar.OrdSet.fsti(66,13-66,41); use=FStar.OrdSet.fst(99,9-100,33)
                                            (=
                                             (FStar.List.Tot.Base.mem
                                              x_9cd1733a5204f989dbb2f01d5984df93_0
                                              @x10
                                              @x6)
                                             (FStar.OrdSet.mem
                                              x_9cd1733a5204f989dbb2f01d5984df93_0
                                              x_8ef5587a6264fd81b0d3cac747e5a773_1
                                              @x10
                                              x_3963c708585e84be8cb36ae94c32dace_3)))
                                           :qid @query.27)))
                                        ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(99,9-100,33)
                                        (and
                                         ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(93,74-93,75)
                                         (or
                                          label_24
                                          ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(99,9-100,33)
                                          (BoxBool_proj_0
                                           (FStar.OrdSet.sorted
                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                            x_8ef5587a6264fd81b0d3cac747e5a773_1
                                            @x6)))
                                         ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(93,74-93,75)
                                         (or
                                          label_25
                                          ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(99,9-100,33)
                                          (not
                                           (=
                                            @x6
                                            (FStar.OrdSet.empty
                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                             x_8ef5587a6264fd81b0d3cac747e5a773_1))))))
                                       :qid @query.26)))
                                    :qid @query.25))))))
                              :qid @query.22)))
                           :qid @query.21))
                         (forall ((@x5 Term))
                          (! (implies
                            (and
                             (HasType
                              @x5
                              (Prims.pure_post U_zero Tm_refine_858fc236f3b44ed65866867688cba12a))
                             ;; def=Prims.fst(368,29-368,90); use=FStar.OrdSet.fst(95,2-100,33)
                             (forall ((@x6 Term))
                              (! ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(95,2-100,33)
                               (Valid
                                ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(95,2-100,33)
                                (ApplyTT @x5 @x6))
                               :pattern ((ApplyTT @x5 @x6))
                               :qid @query.29)))
                            ;; def=Prims.fst(355,2-355,39); use=FStar.OrdSet.fst(95,2-100,33)
                            (and
                             (implies
                              ;; def=FStar.OrdSet.fst(99,12-99,18); use=FStar.OrdSet.fst(99,12-99,18)
                              (=
                               (ApplyTT
                                (ApplyTT
                                 x_8ef5587a6264fd81b0d3cac747e5a773_1
                                 x_157b99e815dc43d99415725267e9c452_2)
                                @x1)
                               (BoxBool true))
                              ;; def=FStar.OrdSet.fst(19,29-93,78); use=FStar.OrdSet.fst(99,24-99,33)
                              (and
                               ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(99,24-99,33)
                               (or
                                label_26
                                ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(99,24-99,33)
                                (BoxBool_proj_0
                                 (FStar.OrdSet.sorted
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_8ef5587a6264fd81b0d3cac747e5a773_1
                                  (Prims.Cons
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_157b99e815dc43d99415725267e9c452_2
                                   (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2)))))
                               ;; def=FStar.OrdSet.fst(91,29-91,36); use=FStar.OrdSet.fst(99,24-99,33)
                               (or
                                label_27
                                ;; def=FStar.OrdSet.fst(91,29-91,36); use=FStar.OrdSet.fst(99,24-99,33)
                                (BoxBool_proj_0
                                 (Prims.uu___is_Cons
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  (FStar.OrdSet.as_list
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_8ef5587a6264fd81b0d3cac747e5a773_1
                                   (Prims.Cons
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_157b99e815dc43d99415725267e9c452_2
                                    (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2))))))
                               ;; def=FStar.OrdSet.fst(92,36-93,77); use=FStar.OrdSet.fst(99,24-99,33)
                               (or
                                label_28
                                ;; def=FStar.OrdSet.fst(92,37-92,53); use=FStar.OrdSet.fst(99,24-99,33)
                                (=
                                 (FStar.OrdSet.head
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_8ef5587a6264fd81b0d3cac747e5a773_1
                                  (FStar.OrdSet.as_list
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_8ef5587a6264fd81b0d3cac747e5a773_1
                                   (Prims.Cons
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_157b99e815dc43d99415725267e9c452_2
                                    (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2))))
                                 x_157b99e815dc43d99415725267e9c452_2)
                                ;; def=FStar.OrdSet.fst(93,36-93,76); use=FStar.OrdSet.fst(99,24-99,33)
                                (and
                                 ;; def=FStar.OrdSet.fst(93,37-93,44); use=FStar.OrdSet.fst(99,24-99,33)
                                 (BoxBool_proj_0
                                  (Prims.uu___is_Cons
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   (FStar.OrdSet.as_list
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_8ef5587a6264fd81b0d3cac747e5a773_1
                                    x_3963c708585e84be8cb36ae94c32dace_3)))
                                 ;; def=FStar.OrdSet.fst(93,48-93,75); use=FStar.OrdSet.fst(99,24-99,33)
                                 (=
                                  (FStar.OrdSet.head
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_8ef5587a6264fd81b0d3cac747e5a773_1
                                   (FStar.OrdSet.as_list
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_8ef5587a6264fd81b0d3cac747e5a773_1
                                    (Prims.Cons
                                     U_zero
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_157b99e815dc43d99415725267e9c452_2
                                     (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2))))
                                  (FStar.OrdSet.head
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_8ef5587a6264fd81b0d3cac747e5a773_1
                                   (FStar.OrdSet.as_list
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_8ef5587a6264fd81b0d3cac747e5a773_1
                                    x_3963c708585e84be8cb36ae94c32dace_3)))))))
                             (implies
                              ;; def=Prims.fst(355,19-355,21); use=FStar.OrdSet.fst(95,2-100,33)
                              (not
                               ;; def=FStar.OrdSet.fst(99,12-99,18); use=FStar.OrdSet.fst(99,12-99,18)
                               (=
                                (ApplyTT
                                 (ApplyTT
                                  x_8ef5587a6264fd81b0d3cac747e5a773_1
                                  x_157b99e815dc43d99415725267e9c452_2)
                                 @x1)
                                (BoxBool true)))
                              ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(95,2-100,33)
                              (forall ((@x6 Term))
                               (! (implies
                                 (and
                                  (HasType @x6 Prims.bool)
                                  ;; def=FStar.OrdSet.fst(99,12-100,33); use=FStar.OrdSet.fst(99,12-100,33)
                                  (=
                                   (ApplyTT
                                    (ApplyTT
                                     x_8ef5587a6264fd81b0d3cac747e5a773_1
                                     x_157b99e815dc43d99415725267e9c452_2)
                                    @x1)
                                   @x6))
                                 ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(95,2-100,33)
                                 (and
                                  ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(100,30-100,32)
                                  (or
                                   label_29
                                   ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(100,30-100,32)
                                   (BoxBool_proj_0
                                    (FStar.OrdSet.sorted
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_8ef5587a6264fd81b0d3cac747e5a773_1
                                     @x2)))
                                  ;; def=FStar.OrdSet.fst(89,14-100,33); use=FStar.OrdSet.fst(100,30-100,32)
                                  (or
                                   label_30
                                   ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(100,30-100,32)
                                   (Valid
                                    ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(100,30-100,32)
                                    (Prims.precedes
                                     (U_succ U_zero)
                                     (U_succ U_zero)
                                     Prims.eqtype
                                     Prims.eqtype
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_9cd1733a5204f989dbb2f01d5984df93_0))
                                   ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(100,30-100,32)
                                   (Valid
                                    ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(100,30-100,32)
                                    (Prims.precedes
                                     U_zero
                                     U_zero
                                     (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
                                     (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
                                     x_8ef5587a6264fd81b0d3cac747e5a773_1
                                     x_8ef5587a6264fd81b0d3cac747e5a773_1))
                                   ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(100,30-100,32)
                                   (Valid
                                    ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(100,30-100,32)
                                    (Prims.precedes
                                     U_zero
                                     U_zero
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_157b99e815dc43d99415725267e9c452_2
                                     x_157b99e815dc43d99415725267e9c452_2))
                                   ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(100,30-100,32)
                                   (Valid
                                    ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(100,30-100,32)
                                    (Prims.precedes
                                     U_zero
                                     U_zero
                                     (FStar.OrdSet.ordset
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      x_8ef5587a6264fd81b0d3cac747e5a773_1)
                                     (FStar.OrdSet.ordset
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      x_8ef5587a6264fd81b0d3cac747e5a773_1)
                                     @x2
                                     x_3963c708585e84be8cb36ae94c32dace_3)))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(95,2-100,33)
                                  (forall ((@x7 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x7
                                       (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                                      ;; def=FStar.OrdSet.fst(89,45-97,10); use=FStar.OrdSet.fst(95,2-100,33)
                                      (= @x2 @x7))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(95,2-100,33)
                                     (forall ((@x8 Term))
                                      (! (implies
                                        (and
                                         (HasType
                                          @x8
                                          (Tm_refine_20e3924bb7d04349125e814b36fc22eb @x2))
                                         ;; def=FStar.OrdSet.fst(90,20-100,33); use=FStar.OrdSet.fst(100,13-100,33)
                                         (=
                                          (FStar.OrdSet.insert_
                                           x_9cd1733a5204f989dbb2f01d5984df93_0
                                           x_8ef5587a6264fd81b0d3cac747e5a773_1
                                           x_157b99e815dc43d99415725267e9c452_2
                                           @x2)
                                          @x8))
                                        ;; def=Prims.fst(322,2-322,58); use=FStar.OrdSet.fst(95,2-100,33)
                                        (forall ((@x9 Term))
                                         (! (implies
                                           (and
                                            (HasType
                                             @x9
                                             (Tm_refine_20e3924bb7d04349125e814b36fc22eb @x2))
                                            ;; def=Prims.fst(322,26-322,41); use=FStar.OrdSet.fst(95,2-100,33)
                                            (=
                                             @x9
                                             (FStar.OrdSet.insert_
                                              x_9cd1733a5204f989dbb2f01d5984df93_0
                                              x_8ef5587a6264fd81b0d3cac747e5a773_1
                                              x_157b99e815dc43d99415725267e9c452_2
                                              @x2))
                                            ;; def=Prims.fst(578,20-578,22); use=FStar.OrdSet.fst(95,2-100,33)
                                            (=
                                             (FStar.OrdSet.insert_
                                              x_9cd1733a5204f989dbb2f01d5984df93_0
                                              x_8ef5587a6264fd81b0d3cac747e5a773_1
                                              x_157b99e815dc43d99415725267e9c452_2
                                              @x2)
                                             @x9))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(95,2-100,33)
                                           (forall ((@x10 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x10
                                                (Prims.list
                                                 U_zero
                                                 x_9cd1733a5204f989dbb2f01d5984df93_0))
                                               ;; def=FStar.OrdSet.fst(90,20-100,33); use=FStar.OrdSet.fst(95,2-100,33)
                                               (=
                                                (Prims.Cons
                                                 U_zero
                                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                                 @x1
                                                 (FStar.OrdSet.insert_
                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                  x_8ef5587a6264fd81b0d3cac747e5a773_1
                                                  x_157b99e815dc43d99415725267e9c452_2
                                                  @x2))
                                                @x10))
                                              ;; def=FStar.OrdSet.fst(19,29-93,78); use=FStar.OrdSet.fst(100,9-100,33)
                                              (and
                                               ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(100,9-100,33)
                                               (or
                                                label_31
                                                ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(100,9-100,33)
                                                (BoxBool_proj_0
                                                 (FStar.OrdSet.sorted
                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                  x_8ef5587a6264fd81b0d3cac747e5a773_1
                                                  (Prims.Cons
                                                   U_zero
                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                   @x1
                                                   (FStar.OrdSet.insert_
                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                    x_8ef5587a6264fd81b0d3cac747e5a773_1
                                                    x_157b99e815dc43d99415725267e9c452_2
                                                    @x2)))))
                                               ;; def=FStar.OrdSet.fst(91,29-91,36); use=FStar.OrdSet.fst(100,9-100,33)
                                               (or
                                                label_32
                                                ;; def=FStar.OrdSet.fst(91,29-91,36); use=FStar.OrdSet.fst(100,9-100,33)
                                                (BoxBool_proj_0
                                                 (Prims.uu___is_Cons
                                                  U_zero
                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                  (FStar.OrdSet.as_list
                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                   x_8ef5587a6264fd81b0d3cac747e5a773_1
                                                   (Prims.Cons
                                                    U_zero
                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                    @x1
                                                    (FStar.OrdSet.insert_
                                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                                     x_8ef5587a6264fd81b0d3cac747e5a773_1
                                                     x_157b99e815dc43d99415725267e9c452_2
                                                     @x2))))))
                                               ;; def=FStar.OrdSet.fst(92,36-93,77); use=FStar.OrdSet.fst(100,9-100,33)
                                               (or
                                                label_33
                                                ;; def=FStar.OrdSet.fst(92,37-92,53); use=FStar.OrdSet.fst(100,9-100,33)
                                                (=
                                                 (FStar.OrdSet.head
                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                  x_8ef5587a6264fd81b0d3cac747e5a773_1
                                                  (FStar.OrdSet.as_list
                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                   x_8ef5587a6264fd81b0d3cac747e5a773_1
                                                   (Prims.Cons
                                                    U_zero
                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                    @x1
                                                    (FStar.OrdSet.insert_
                                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                                     x_8ef5587a6264fd81b0d3cac747e5a773_1
                                                     x_157b99e815dc43d99415725267e9c452_2
                                                     @x2))))
                                                 x_157b99e815dc43d99415725267e9c452_2)
                                                ;; def=FStar.OrdSet.fst(93,36-93,76); use=FStar.OrdSet.fst(100,9-100,33)
                                                (and
                                                 ;; def=FStar.OrdSet.fst(93,37-93,44); use=FStar.OrdSet.fst(100,9-100,33)
                                                 (BoxBool_proj_0
                                                  (Prims.uu___is_Cons
                                                   U_zero
                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                   (FStar.OrdSet.as_list
                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                    x_8ef5587a6264fd81b0d3cac747e5a773_1
                                                    x_3963c708585e84be8cb36ae94c32dace_3)))
                                                 ;; def=FStar.OrdSet.fst(93,48-93,75); use=FStar.OrdSet.fst(100,9-100,33)
                                                 (=
                                                  (FStar.OrdSet.head
                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                   x_8ef5587a6264fd81b0d3cac747e5a773_1
                                                   (FStar.OrdSet.as_list
                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                    x_8ef5587a6264fd81b0d3cac747e5a773_1
                                                    (Prims.Cons
                                                     U_zero
                                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                                     @x1
                                                     (FStar.OrdSet.insert_
                                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                                      x_8ef5587a6264fd81b0d3cac747e5a773_1
                                                      x_157b99e815dc43d99415725267e9c452_2
                                                      @x2))))
                                                  (FStar.OrdSet.head
                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                   x_8ef5587a6264fd81b0d3cac747e5a773_1
                                                   (FStar.OrdSet.as_list
                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                    x_8ef5587a6264fd81b0d3cac747e5a773_1
                                                    x_3963c708585e84be8cb36ae94c32dace_3)))))))
                                             :qid @query.34)))
                                          :qid @query.33)))
                                       :qid @query.32)))
                                    :qid @query.31))))
                                :qid @query.30)))))
                           :qid @query.28))))
                       :qid @query.20)))))
                  :qid @query.18))))
              :qid @query.10)))
           :qid @query.9)))))
      :qid @query.7))))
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
(echo "label_33")
(echo "label_32")
(echo "label_31")
(echo "label_30")
(echo "label_29")
(echo "label_28")
(echo "label_27")
(echo "label_26")
(echo "label_25")
(echo "label_24")
(echo "label_23")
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

; QUERY ID: (FStar.OrdSet.insert', 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7e40605777ee2b7c5b2368d3aae99032 (Term Term Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(89,14-100,33); use=FStar.OrdSet.fst(94,0-100,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_7e40605777ee2b7c5b2368d3aae99032 @x0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_7e40605777ee2b7c5b2368d3aae99032 @x0 @x1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7e40605777ee2b7c5b2368d3aae99032))
  :named refinement_kinding_Tm_refine_7e40605777ee2b7c5b2368d3aae99032))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(89,14-100,33); use=FStar.OrdSet.fst(94,0-100,33)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7e40605777ee2b7c5b2368d3aae99032 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 (FStar.OrdSet.ordset @x2 @x4))
      ;; def=FStar.OrdSet.fst(89,14-100,33); use=FStar.OrdSet.fst(94,0-100,33)
      ;; def=FStar.OrdSet.fst(89,14-100,33); use=FStar.OrdSet.fst(94,0-100,33)
      (or
       ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(95,2-100,33)
       (Valid
        ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(95,2-100,33)
        (Prims.precedes (U_succ U_zero) (U_succ U_zero) Prims.eqtype Prims.eqtype @x2 @x3))
       ;; def=FStar.OrdSet.fst(89,14-100,33); use=FStar.OrdSet.fst(94,0-100,33)
       (and
        ;; def=FStar.OrdSet.fst(89,14-94,18); use=FStar.OrdSet.fst(94,0-100,33)
        (Valid
         ;; def=FStar.OrdSet.fst(89,14-94,18); use=FStar.OrdSet.fst(94,0-100,33)
         (Prims.op_Equals_Equals_Equals (U_succ U_zero) Prims.eqtype Prims.eqtype @x2 @x3))
        ;; def=FStar.OrdSet.fst(89,27-100,33); use=FStar.OrdSet.fst(94,0-100,33)
        (or
         ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(95,2-100,33)
         (Valid
          ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(95,2-100,33)
          (Prims.precedes U_zero U_zero (FStar.OrdSet.cmp @x2) (FStar.OrdSet.cmp @x3) @x4 @x5))
         ;; def=FStar.OrdSet.fst(89,27-100,33); use=FStar.OrdSet.fst(94,0-100,33)
         (and
          ;; def=FStar.OrdSet.fst(89,27-94,21); use=FStar.OrdSet.fst(94,0-100,33)
          (Valid
           ;; def=FStar.OrdSet.fst(89,27-94,21); use=FStar.OrdSet.fst(94,0-100,33)
           (Prims.op_Equals_Equals_Equals
            U_zero
            (FStar.OrdSet.cmp @x2)
            (FStar.OrdSet.cmp @x3)
            @x4
            @x5))
          ;; def=FStar.OrdSet.fst(89,38-100,33); use=FStar.OrdSet.fst(94,0-100,33)
          (or
           ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(95,2-100,33)
           (Valid
            ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(95,2-100,33)
            (Prims.precedes U_zero U_zero @x2 @x3 @x6 @x7))
           ;; def=FStar.OrdSet.fst(89,38-100,33); use=FStar.OrdSet.fst(94,0-100,33)
           (and
            ;; def=FStar.OrdSet.fst(89,38-94,23); use=FStar.OrdSet.fst(94,0-100,33)
            (Valid
             ;; def=FStar.OrdSet.fst(89,38-94,23); use=FStar.OrdSet.fst(94,0-100,33)
             (Prims.op_Equals_Equals_Equals U_zero @x2 @x3 @x6 @x7))
            ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(95,2-100,33)
            (Valid
             ;; def=FStar.OrdSet.fst(95,2-100,33); use=FStar.OrdSet.fst(95,2-100,33)
             (Prims.precedes
              U_zero
              U_zero
              (FStar.OrdSet.ordset @x2 @x4)
              (FStar.OrdSet.ordset @x3 @x5)
              @x1
              @x8))))))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_7e40605777ee2b7c5b2368d3aae99032 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_7e40605777ee2b7c5b2368d3aae99032))
  :named refinement_interpretation_Tm_refine_7e40605777ee2b7c5b2368d3aae99032))
; haseq for Tm_refine_7e40605777ee2b7c5b2368d3aae99032
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(89,14-100,33); use=FStar.OrdSet.fst(94,0-100,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_7e40605777ee2b7c5b2368d3aae99032 @x0 @x1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x2))))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_7e40605777ee2b7c5b2368d3aae99032 @x0 @x1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_7e40605777ee2b7c5b2368d3aae99032))
  :named haseqTm_refine_7e40605777ee2b7c5b2368d3aae99032))



; Encoding query formula : forall (_: Prims.eqtype)
;   (f: FStar.OrdSet.cmp _)
;   (x: _)
;   (s: FStar.OrdSet.ordset _ f)
;   (a: Prims.eqtype)
;   (f: FStar.OrdSet.cmp a)
;   (x: a)
;   (s:
;   FStar.OrdSet.ordset a f
;     {a << _ \/ a === _ /\ (f << f \/ f === f /\ (x << x \/ x === x /\ s << s))}).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (l: FStar.OrdSet.ordset a f)
;     (b:
;     l:
;     Prims.list a
;       { FStar.OrdSet.sorted f l /\
;         (forall (x: a). FStar.List.Tot.Base.mem x l = FStar.OrdSet.mem x s) }).
;     FStar.OrdSet.as_list s == b ==>
;     (forall (b:
;         l:
;         Prims.list a
;           { FStar.OrdSet.sorted f l /\
;             (forall (x: a). FStar.List.Tot.Base.mem x l = FStar.OrdSet.mem x l) }).
;         FStar.OrdSet.as_list l == b ==>
;         Cons? b ==>
;         (FStar.OrdSet.sorted f b /\
;           (forall (x: a). FStar.List.Tot.Base.mem x b = FStar.OrdSet.mem x l) ==>
;           FStar.OrdSet.sorted f b /\ b <> FStar.OrdSet.empty) /\
;         (~(FStar.OrdSet.head b = x) ==>
;           Cons? b ==>
;           (FStar.OrdSet.sorted f b /\
;             (forall (x: a). FStar.List.Tot.Base.mem x b = FStar.OrdSet.mem x l) ==>
;             FStar.OrdSet.sorted f b /\ b <> FStar.OrdSet.empty) /\
;           (forall (any_result:
;               l:
;               Prims.list a
;                 { FStar.OrdSet.sorted f l /\
;                   (forall (x: a). FStar.List.Tot.Base.mem x l = FStar.OrdSet.mem x l) }).
;               b == any_result ==>
;               (forall (any_result: a).
;                   FStar.OrdSet.head b == any_result ==>
;                   FStar.OrdSet.sorted f b /\
;                   (forall (x: a). FStar.List.Tot.Base.mem x b = FStar.OrdSet.mem x s) ==>
;                   FStar.OrdSet.sorted f b /\ b <> FStar.OrdSet.empty))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec insert'’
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
   ;; def=FStar.OrdSet.fst(94,0-100,33); use=FStar.OrdSet.fst(94,0-100,33)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.OrdSet.cmp @x0))
       (HasType @x2 @x0)
       (HasType @x3 (FStar.OrdSet.ordset @x0 @x1))
       (HasType @x4 Prims.eqtype)
       (HasType @x5 (FStar.OrdSet.cmp @x4))
       (HasType @x6 @x4)
       (HasType @x7 (Tm_refine_7e40605777ee2b7c5b2368d3aae99032 @x4 @x0 @x5 @x1 @x6 @x2 @x3)))
      ;; def=FStar.OrdSet.fst(89,14-100,33); use=FStar.OrdSet.fst(94,0-100,33)
      (forall ((@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x8 (FStar.OrdSet.ordset @x4 @x5))
          (HasType @x9 (Tm_refine_5fff8da0311814467259576ee670e72d @x4 @x5 @x7))
          ;; def=FStar.OrdSet.fst(90,40-90,53); use=FStar.OrdSet.fst(94,8-94,15)
          (= (FStar.OrdSet.as_list @x4 @x5 @x7) @x9))
         ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(94,8-94,15)
         (forall ((@x10 Term))
          (! (implies
            (and
             (HasType @x10 (Tm_refine_5fff8da0311814467259576ee670e72d @x4 @x5 @x8))
             ;; def=FStar.OrdSet.fst(90,61-90,74); use=FStar.OrdSet.fst(94,8-94,15)
             (= (FStar.OrdSet.as_list @x4 @x5 @x8) @x10)
             ;; def=FStar.OrdSet.fst(91,29-91,36); use=FStar.OrdSet.fst(94,8-94,15)
             (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x4 @x10)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(94,8-94,15)
            (and
             (implies
              ;; def=FStar.OrdSet.fsti(65,2-66,42); use=FStar.OrdSet.fst(94,8-94,15)
              (and
               ;; def=FStar.OrdSet.fsti(65,2-65,12); use=FStar.OrdSet.fst(94,8-94,15)
               (BoxBool_proj_0 (FStar.OrdSet.sorted @x4 @x5 @x10))
               ;; def=FStar.OrdSet.fsti(66,2-66,42); use=FStar.OrdSet.fst(94,8-94,15)
               (forall ((@x11 Term))
                (! (implies
                  (HasType @x11 @x4)
                  ;; def=FStar.OrdSet.fsti(66,13-66,41); use=FStar.OrdSet.fst(94,8-94,15)
                  (= (FStar.List.Tot.Base.mem @x4 @x11 @x10) (FStar.OrdSet.mem @x4 @x5 @x11 @x8)))
                 :qid @query.3)))
              ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(94,8-94,15)
              (and
               ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(92,48-92,49)
               (or
                label_1
                ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(94,8-94,15)
                (BoxBool_proj_0 (FStar.OrdSet.sorted @x4 @x5 @x10)))
               ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(92,48-92,49)
               (or
                label_2
                ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(94,8-94,15)
                (not (= @x10 (FStar.OrdSet.empty @x4 @x5))))))
             (implies
              ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(94,8-94,15)
              (and
               ;; def=FStar.OrdSet.fst(92,37-92,53); use=FStar.OrdSet.fst(94,8-94,15)
               (not
                ;; def=FStar.OrdSet.fst(92,37-92,53); use=FStar.OrdSet.fst(94,8-94,15)
                (= (FStar.OrdSet.head @x4 @x5 @x10) @x6))
               ;; def=FStar.OrdSet.fst(93,37-93,44); use=FStar.OrdSet.fst(94,8-94,15)
               (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x4 @x9)))
              ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(94,8-94,15)
              (and
               (implies
                ;; def=FStar.OrdSet.fsti(65,2-66,42); use=FStar.OrdSet.fst(94,8-94,15)
                (and
                 ;; def=FStar.OrdSet.fsti(65,2-65,12); use=FStar.OrdSet.fst(94,8-94,15)
                 (BoxBool_proj_0 (FStar.OrdSet.sorted @x4 @x5 @x10))
                 ;; def=FStar.OrdSet.fsti(66,2-66,42); use=FStar.OrdSet.fst(94,8-94,15)
                 (forall ((@x11 Term))
                  (! (implies
                    (HasType @x11 @x4)
                    ;; def=FStar.OrdSet.fsti(66,13-66,41); use=FStar.OrdSet.fst(94,8-94,15)
                    (= (FStar.List.Tot.Base.mem @x4 @x11 @x10) (FStar.OrdSet.mem @x4 @x5 @x11 @x8)))
                   :qid @query.4)))
                ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(94,8-94,15)
                (and
                 ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(93,59-93,60)
                 (or
                  label_3
                  ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(94,8-94,15)
                  (BoxBool_proj_0 (FStar.OrdSet.sorted @x4 @x5 @x10)))
                 ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(93,59-93,60)
                 (or
                  label_4
                  ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(94,8-94,15)
                  (not (= @x10 (FStar.OrdSet.empty @x4 @x5))))))
               ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(94,8-94,15)
               (forall ((@x11 Term))
                (! (implies
                  (and
                   (HasType @x11 (Tm_refine_5fff8da0311814467259576ee670e72d @x4 @x5 @x8))
                   ;; def=FStar.OrdSet.fsti(40,33-40,34); use=FStar.OrdSet.fst(94,8-94,15)
                   (= @x10 @x11))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(94,8-94,15)
                  (forall ((@x12 Term))
                   (! (implies
                     (and
                      (HasType @x12 @x4)
                      ;; def=FStar.OrdSet.fst(94,8-94,15); use=FStar.OrdSet.fst(94,8-94,15)
                      (= (FStar.OrdSet.head @x4 @x5 @x10) @x12)
                      ;; def=FStar.OrdSet.fsti(65,2-65,12); use=FStar.OrdSet.fst(94,8-94,15)
                      (BoxBool_proj_0 (FStar.OrdSet.sorted @x4 @x5 @x9))
                      ;; def=FStar.OrdSet.fsti(66,2-66,42); use=FStar.OrdSet.fst(94,8-94,15)
                      (forall ((@x13 Term))
                       (! (implies
                         (HasType @x13 @x4)
                         ;; def=FStar.OrdSet.fsti(66,13-66,41); use=FStar.OrdSet.fst(94,8-94,15)
                         (=
                          (FStar.List.Tot.Base.mem @x4 @x13 @x9)
                          (FStar.OrdSet.mem @x4 @x5 @x13 @x7)))
                        :qid @query.7)))
                     ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(94,8-94,15)
                     (and
                      ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(93,74-93,75)
                      (or
                       label_5
                       ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(94,8-94,15)
                       (BoxBool_proj_0 (FStar.OrdSet.sorted @x4 @x5 @x9)))
                      ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(93,74-93,75)
                      (or
                       label_6
                       ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(94,8-94,15)
                       (not (= @x9 (FStar.OrdSet.empty @x4 @x5))))))
                    :qid @query.6)))
                 :qid @query.5))))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.OrdSet.insert', 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; f : FStar.OrdSet.cmp a (FStar.OrdSet.cmp a)
(declare-fun x_8ef5587a6264fd81b0d3cac747e5a773_1 () Term)
; binder_x_8ef5587a6264fd81b0d3cac747e5a773_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_8ef5587a6264fd81b0d3cac747e5a773_1
   (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_8ef5587a6264fd81b0d3cac747e5a773_1))
; l : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_2 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_2
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_2))
(declare-fun Tm_refine_bbc2fc7f903339e9e3bfd69ed34b3ea1 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(102,19-105,37); use=FStar.OrdSet.fst(102,19-105,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_bbc2fc7f903339e9e3bfd69ed34b3ea1 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bbc2fc7f903339e9e3bfd69ed34b3ea1 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bbc2fc7f903339e9e3bfd69ed34b3ea1))
  :named refinement_kinding_Tm_refine_bbc2fc7f903339e9e3bfd69ed34b3ea1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(102,19-105,37); use=FStar.OrdSet.fst(102,19-105,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bbc2fc7f903339e9e3bfd69ed34b3ea1 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.OrdSet.fst(102,19-105,37); use=FStar.OrdSet.fst(102,19-105,37)
      ;; def=FStar.OrdSet.fst(102,19-105,37); use=FStar.OrdSet.fst(102,19-105,37)
      (or
       ;; def=FStar.OrdSet.fst(103,2-105,37); use=FStar.OrdSet.fst(103,2-105,37)
       (Valid
        ;; def=FStar.OrdSet.fst(103,2-105,37); use=FStar.OrdSet.fst(103,2-105,37)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         @x2
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.OrdSet.fst(102,19-105,37); use=FStar.OrdSet.fst(102,19-105,37)
       (and
        ;; def=FStar.OrdSet.fst(102,19-102,20); use=FStar.OrdSet.fst(102,19-102,20)
        (Valid
         ;; def=FStar.OrdSet.fst(102,19-102,20); use=FStar.OrdSet.fst(102,19-102,20)
         (Prims.op_Equals_Equals_Equals
          (U_succ U_zero)
          Prims.eqtype
          Prims.eqtype
          @x2
          x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.OrdSet.fst(102,21-105,37); use=FStar.OrdSet.fst(102,21-105,37)
        (or
         ;; def=FStar.OrdSet.fst(103,2-105,37); use=FStar.OrdSet.fst(103,2-105,37)
         (Valid
          ;; def=FStar.OrdSet.fst(103,2-105,37); use=FStar.OrdSet.fst(103,2-105,37)
          (Prims.precedes
           U_zero
           U_zero
           (FStar.OrdSet.cmp @x2)
           (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
           @x3
           x_8ef5587a6264fd81b0d3cac747e5a773_1))
         ;; def=FStar.OrdSet.fst(102,21-105,37); use=FStar.OrdSet.fst(102,21-105,37)
         (and
          ;; def=FStar.OrdSet.fst(102,21-102,22); use=FStar.OrdSet.fst(102,21-102,22)
          (Valid
           ;; def=FStar.OrdSet.fst(102,21-102,22); use=FStar.OrdSet.fst(102,21-102,22)
           (Prims.op_Equals_Equals_Equals
            U_zero
            (FStar.OrdSet.cmp @x2)
            (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
            @x3
            x_8ef5587a6264fd81b0d3cac747e5a773_1))
          ;; def=FStar.OrdSet.fst(103,2-105,37); use=FStar.OrdSet.fst(103,2-105,37)
          (Valid
           ;; def=FStar.OrdSet.fst(103,2-105,37); use=FStar.OrdSet.fst(103,2-105,37)
           (Prims.precedes
            U_zero
            U_zero
            (Prims.list U_zero @x2)
            (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
            @x1
            x_b7e5de572d8603e64ece0cd9fa03750b_2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bbc2fc7f903339e9e3bfd69ed34b3ea1 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_bbc2fc7f903339e9e3bfd69ed34b3ea1))
  :named refinement_interpretation_Tm_refine_bbc2fc7f903339e9e3bfd69ed34b3ea1))
; haseq for Tm_refine_bbc2fc7f903339e9e3bfd69ed34b3ea1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(102,19-105,37); use=FStar.OrdSet.fst(102,19-105,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bbc2fc7f903339e9e3bfd69ed34b3ea1 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bbc2fc7f903339e9e3bfd69ed34b3ea1 @x0 @x1))))
    :qid haseqTm_refine_bbc2fc7f903339e9e3bfd69ed34b3ea1))
  :named haseqTm_refine_bbc2fc7f903339e9e3bfd69ed34b3ea1))
(declare-fun FStar.OrdSet.distinct_ (Term Term Term) Term)

; f: cmp a -> l: list a {a << a \/ a === a /\ (f << f \/ f === f /\ l << l)} -> ordset a f
(declare-fun Tm_arrow_ec9b35495e05afee058df07342f48311 () Term)
; kinding_Tm_arrow_ec9b35495e05afee058df07342f48311
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_ec9b35495e05afee058df07342f48311 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_ec9b35495e05afee058df07342f48311))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(102,19-105,37); use=FStar.OrdSet.fst(102,19-105,37)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_ec9b35495e05afee058df07342f48311)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_ec9b35495e05afee058df07342f48311))
    :qid FStar.OrdSet_pre_typing_Tm_arrow_ec9b35495e05afee058df07342f48311))
  :named FStar.OrdSet_pre_typing_Tm_arrow_ec9b35495e05afee058df07342f48311))
; interpretation_Tm_arrow_ec9b35495e05afee058df07342f48311
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(102,19-105,37); use=FStar.OrdSet.fst(102,19-105,37)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_ec9b35495e05afee058df07342f48311)
     (and
      ;; def=FStar.OrdSet.fst(102,19-105,37); use=FStar.OrdSet.fst(102,19-105,37)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (FStar.OrdSet.cmp @x1))
          (HasType @x3 (Tm_refine_bbc2fc7f903339e9e3bfd69ed34b3ea1 @x1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) (FStar.OrdSet.ordset @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.OrdSet_interpretation_Tm_arrow_ec9b35495e05afee058df07342f48311.1))
      (IsTotFun @x0)
      ;; def=FStar.OrdSet.fst(102,19-105,37); use=FStar.OrdSet.fst(102,19-105,37)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.OrdSet_interpretation_Tm_arrow_ec9b35495e05afee058df07342f48311.2))
      ;; def=FStar.OrdSet.fst(102,19-105,37); use=FStar.OrdSet.fst(102,19-105,37)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 (FStar.OrdSet.cmp @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.OrdSet_interpretation_Tm_arrow_ec9b35495e05afee058df07342f48311.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_ec9b35495e05afee058df07342f48311))
    :qid FStar.OrdSet_interpretation_Tm_arrow_ec9b35495e05afee058df07342f48311))
  :named FStar.OrdSet_interpretation_Tm_arrow_ec9b35495e05afee058df07342f48311))
(declare-fun FStar.OrdSet.distinct_@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(102,8-102,17); use=FStar.OrdSet.fst(102,8-102,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.OrdSet.distinct_@tok @x0) @x1) @x2)
     (FStar.OrdSet.distinct_ @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT FStar.OrdSet.distinct_@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.OrdSet.distinct_))
  :named token_correspondence_FStar.OrdSet.distinct_))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(102,8-102,17); use=FStar.OrdSet.fst(102,8-102,17)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.OrdSet.distinct_@tok Tm_arrow_ec9b35495e05afee058df07342f48311))
     ;; def=FStar.OrdSet.fst(102,8-102,17); use=FStar.OrdSet.fst(102,8-102,17)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.OrdSet.distinct_@tok @x1) @x2) @x3)
        (FStar.OrdSet.distinct_ @x1 @x2 @x3))
       :pattern ((FStar.OrdSet.distinct_ @x1 @x2 @x3))
       :qid function_token_typing_FStar.OrdSet.distinct_.1)))
    :pattern ((ApplyTT @x0 FStar.OrdSet.distinct_@tok))
    :qid function_token_typing_FStar.OrdSet.distinct_))
  :named function_token_typing_FStar.OrdSet.distinct_))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(102,8-102,17); use=FStar.OrdSet.fst(102,8-102,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (Tm_refine_bbc2fc7f903339e9e3bfd69ed34b3ea1 @x0 @x1)))
     (HasType (FStar.OrdSet.distinct_ @x0 @x1 @x2) (FStar.OrdSet.ordset @x0 @x1)))
    :pattern ((FStar.OrdSet.distinct_ @x0 @x1 @x2))
    :qid typing_FStar.OrdSet.distinct_))
  :named typing_FStar.OrdSet.distinct_))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (FStar.OrdSet.ordset a f)).
;   (forall (x: FStar.OrdSet.ordset a f). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (l == [] ==> FStar.OrdSet.sorted f []) /\
;   (~(Nil? l) ==> (forall (b: a) (b: Prims.list a). l == b :: b ==> a << a \/ (f << f \/ b << l)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec distinct'’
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
       (HasType
        @x0
        (Prims.pure_post
         U_zero
         (FStar.OrdSet.ordset
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_8ef5587a6264fd81b0d3cac747e5a773_1)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.OrdSet.fst(103,2-105,37)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(103,2-105,37)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(103,2-105,37)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(103,2-105,37)
      (and
       (implies
        ;; def=FStar.OrdSet.fst(102,23-102,24); use=FStar.OrdSet.fst(103,8-103,9)
        (and
         ;; def=FStar.OrdSet.fst(102,23-102,24); use=FStar.OrdSet.fst(103,8-103,9)
         (not
          ;; def=FStar.OrdSet.fst(102,23-102,24); use=FStar.OrdSet.fst(103,8-103,9)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_2)))
         ;; def=FStar.OrdSet.fst(102,23-102,24); use=FStar.OrdSet.fst(103,8-103,9)
         (not
          ;; def=FStar.OrdSet.fst(102,23-102,24); use=FStar.OrdSet.fst(103,8-103,9)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_2))))
        label_1)
       (implies
        ;; def=FStar.OrdSet.fst(102,23-104,6); use=FStar.OrdSet.fst(103,8-104,6)
        (=
         x_b7e5de572d8603e64ece0cd9fa03750b_2
         (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(104,11-104,13)
        (or
         label_2
         ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(104,11-104,13)
         (BoxBool_proj_0
          (FStar.OrdSet.sorted
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_8ef5587a6264fd81b0d3cac747e5a773_1
           (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))))
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.OrdSet.fst(103,2-105,37)
        (not
         ;; def=FStar.OrdSet.fst(102,23-102,24); use=FStar.OrdSet.fst(103,8-103,9)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           U_zero
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_b7e5de572d8603e64ece0cd9fa03750b_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(103,2-105,37)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(103,2-105,37)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
               ;; def=FStar.OrdSet.fst(102,23-105,8); use=FStar.OrdSet.fst(103,8-105,8)
               (=
                x_b7e5de572d8603e64ece0cd9fa03750b_2
                (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2)))
              ;; def=FStar.OrdSet.fst(102,19-105,37); use=FStar.OrdSet.fst(105,35-105,36)
              (or
               label_3
               ;; def=FStar.OrdSet.fst(103,2-105,37); use=FStar.OrdSet.fst(105,35-105,36)
               (Valid
                ;; def=FStar.OrdSet.fst(103,2-105,37); use=FStar.OrdSet.fst(105,35-105,36)
                (Prims.precedes
                 (U_succ U_zero)
                 (U_succ U_zero)
                 Prims.eqtype
                 Prims.eqtype
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_9cd1733a5204f989dbb2f01d5984df93_0))
               ;; def=FStar.OrdSet.fst(103,2-105,37); use=FStar.OrdSet.fst(105,35-105,36)
               (Valid
                ;; def=FStar.OrdSet.fst(103,2-105,37); use=FStar.OrdSet.fst(105,35-105,36)
                (Prims.precedes
                 U_zero
                 U_zero
                 (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
                 (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
                 x_8ef5587a6264fd81b0d3cac747e5a773_1
                 x_8ef5587a6264fd81b0d3cac747e5a773_1))
               ;; def=FStar.OrdSet.fst(103,2-105,37); use=FStar.OrdSet.fst(105,35-105,36)
               (Valid
                ;; def=FStar.OrdSet.fst(103,2-105,37); use=FStar.OrdSet.fst(105,35-105,36)
                (Prims.precedes
                 U_zero
                 U_zero
                 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                 @x2
                 x_b7e5de572d8603e64ece0cd9fa03750b_2))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.OrdSet.distinct', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.OrdSet.insert_ (Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.OrdSet.insert_.fuel_instrumented (Fuel Term Term Term Term) Term)
(declare-fun Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617 (Term Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.OrdSet.insert'; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(94,8-94,15); use=FStar.OrdSet.fst(94,8-94,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.OrdSet.insert_ @x0 @x1 @x2 @x3)
     (FStar.OrdSet.insert_.fuel_instrumented MaxFuel @x0 @x1 @x2 @x3))
    :pattern ((FStar.OrdSet.insert_ @x0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.OrdSet.insert_.fuel_instrumented))
  :named @fuel_correspondence_FStar.OrdSet.insert_.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.OrdSet.insert'; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(94,8-94,15); use=FStar.OrdSet.fst(94,8-94,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.OrdSet.insert_.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4)
     (FStar.OrdSet.insert_.fuel_instrumented ZFuel @x1 @x2 @x3 @x4))
    :pattern ((FStar.OrdSet.insert_.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.OrdSet.insert_.fuel_instrumented))
  :named @fuel_irrelevance_FStar.OrdSet.insert_.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.OrdSet.insert'
;;; Fact-ids: Name FStar.OrdSet.insert'; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(94,8-94,15); use=FStar.OrdSet.fst(94,8-94,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (FStar.OrdSet.cmp @x1))
      (HasType @x3 @x1)
      (HasType @x4 (FStar.OrdSet.ordset @x1 @x2)))
     (=
      (FStar.OrdSet.insert_.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4)
      (let ((@lb5 @x4))
       (ite
        (is-Prims.Nil @lb5)
        (Prims.Cons U_zero @x1 @x3 (Prims.Nil U_zero @x1))
        (ite
         (is-Prims.Cons @lb5)
         (let ((@lb6 (Prims.op_Equality @x1 @x3 (Prims.Cons_@hd @lb5))))
          (ite
           (= @lb6 (BoxBool true))
           (Prims.Cons U_zero @x1 (Prims.Cons_@hd @lb5) (Prims.Cons_@tl @lb5))
           (let ((@lb7 (ApplyTT (ApplyTT @x2 @x3) (Prims.Cons_@hd @lb5))))
            (ite
             (= @lb7 (BoxBool true))
             (Prims.Cons
              U_zero
              @x1
              @x3
              (Prims.Cons U_zero @x1 (Prims.Cons_@hd @lb5) (Prims.Cons_@tl @lb5)))
             (Prims.Cons
              U_zero
              @x1
              (Prims.Cons_@hd @lb5)
              (FStar.OrdSet.insert_.fuel_instrumented @u0 @x1 @x2 @x3 (Prims.Cons_@tl @lb5)))))))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.OrdSet.insert_.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.OrdSet.insert_.fuel_instrumented))
  :named equation_with_fuel_FStar.OrdSet.insert_.fuel_instrumented))
; haseq for Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617
;;; Fact-ids: Name FStar.OrdSet.insert'; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(90,20-93,80); use=FStar.OrdSet.fst(94,8-94,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_c2eeea8ff924bfdbee4bf4205b3fe617))
  :named haseqTm_refine_c2eeea8ff924bfdbee4bf4205b3fe617))
; refinement_interpretation
;;; Fact-ids: Name FStar.OrdSet.insert'; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(90,20-93,80); use=FStar.OrdSet.fst(94,8-94,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.OrdSet.ordset @x2 @x3))
      ;; def=FStar.OrdSet.fst(91,29-91,36); use=FStar.OrdSet.fst(94,8-94,15)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 (FStar.OrdSet.as_list @x2 @x3 @x1)))
      ;; def=FStar.OrdSet.fst(92,36-93,77); use=FStar.OrdSet.fst(94,8-94,15)
      (or
       ;; def=FStar.OrdSet.fst(92,37-92,53); use=FStar.OrdSet.fst(94,8-94,15)
       (= (FStar.OrdSet.head @x2 @x3 (FStar.OrdSet.as_list @x2 @x3 @x1)) @x4)
       ;; def=FStar.OrdSet.fst(93,36-93,76); use=FStar.OrdSet.fst(94,8-94,15)
       (and
        ;; def=FStar.OrdSet.fst(93,37-93,44); use=FStar.OrdSet.fst(94,8-94,15)
        (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 (FStar.OrdSet.as_list @x2 @x3 @x5)))
        ;; def=FStar.OrdSet.fst(93,48-93,75); use=FStar.OrdSet.fst(94,8-94,15)
        (=
         (FStar.OrdSet.head @x2 @x3 (FStar.OrdSet.as_list @x2 @x3 @x1))
         (FStar.OrdSet.head @x2 @x3 (FStar.OrdSet.as_list @x2 @x3 @x5)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617))
  :named refinement_interpretation_Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617))
; refinement kinding
;;; Fact-ids: Name FStar.OrdSet.insert'; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(90,20-93,80); use=FStar.OrdSet.fst(94,8-94,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617))
  :named refinement_kinding_Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.OrdSet.insert'; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(94,8-94,15); use=FStar.OrdSet.fst(94,8-94,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (FStar.OrdSet.cmp @x1))
      (HasType @x3 @x1)
      (HasType @x4 (FStar.OrdSet.ordset @x1 @x2)))
     (HasType
      (FStar.OrdSet.insert_.fuel_instrumented @u0 @x1 @x2 @x3 @x4)
      (Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.OrdSet.insert_.fuel_instrumented @u0 @x1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.OrdSet.insert_.fuel_instrumented))
  :named token_correspondence_FStar.OrdSet.insert_.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.insert'; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(94,8-94,15); use=FStar.OrdSet.fst(94,8-94,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 @x0)
      (HasType @x3 (FStar.OrdSet.ordset @x0 @x1)))
     (HasType
      (FStar.OrdSet.insert_ @x0 @x1 @x2 @x3)
      (Tm_refine_c2eeea8ff924bfdbee4bf4205b3fe617 @x0 @x1 @x2 @x3)))
    :pattern ((FStar.OrdSet.insert_ @x0 @x1 @x2 @x3))
    :qid typing_FStar.OrdSet.insert_))
  :named typing_FStar.OrdSet.insert_))
(push) ;; push{1
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; f : FStar.OrdSet.cmp a (FStar.OrdSet.cmp a)
(declare-fun x_8ef5587a6264fd81b0d3cac747e5a773_1 () Term)
; binder_x_8ef5587a6264fd81b0d3cac747e5a773_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_8ef5587a6264fd81b0d3cac747e5a773_1
   (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_8ef5587a6264fd81b0d3cac747e5a773_1))
; x : a (a)
(declare-fun x_157b99e815dc43d99415725267e9c452_2 () Term)
; binder_x_157b99e815dc43d99415725267e9c452_2
;;; Fact-ids: 
(assert
 (! (HasType x_157b99e815dc43d99415725267e9c452_2 x_9cd1733a5204f989dbb2f01d5984df93_0)
  :named binder_x_157b99e815dc43d99415725267e9c452_2))
; s : FStar.OrdSet.ordset a f (FStar.OrdSet.ordset a f)
(declare-fun x_3963c708585e84be8cb36ae94c32dace_3 () Term)
; binder_x_3963c708585e84be8cb36ae94c32dace_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_3963c708585e84be8cb36ae94c32dace_3
   (FStar.OrdSet.ordset x_9cd1733a5204f989dbb2f01d5984df93_0 x_8ef5587a6264fd81b0d3cac747e5a773_1))
  :named binder_x_3963c708585e84be8cb36ae94c32dace_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.OrdSet.insert_mem (Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.OrdSet.insert_mem@tok () Term)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_571723a66269abbd15ea013b9c33a2a3 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_571723a66269abbd15ea013b9c33a2a3 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_571723a66269abbd15ea013b9c33a2a3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(107,21-109,48); use=FStar.OrdSet.fst(109,21-109,31)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_571723a66269abbd15ea013b9c33a2a3)
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.OrdSet.ordset
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_8ef5587a6264fd81b0d3cac747e5a773_1))
      ;; def=FStar.OrdSet.fst(107,21-109,48); use=FStar.OrdSet.fst(109,21-109,31)
      ;; def=FStar.OrdSet.fst(107,21-109,48); use=FStar.OrdSet.fst(109,21-109,31)
      (or
       ;; def=FStar.OrdSet.fst(109,4-109,48); use=FStar.OrdSet.fst(109,21-109,31)
       (Valid
        ;; def=FStar.OrdSet.fst(109,4-109,48); use=FStar.OrdSet.fst(109,21-109,31)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.OrdSet.fst(109,4-109,48); use=FStar.OrdSet.fst(109,21-109,31)
       (Valid
        ;; def=FStar.OrdSet.fst(109,4-109,48); use=FStar.OrdSet.fst(109,21-109,31)
        (Prims.precedes
         U_zero
         U_zero
         (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
         (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
         x_8ef5587a6264fd81b0d3cac747e5a773_1
         x_8ef5587a6264fd81b0d3cac747e5a773_1))
       ;; def=FStar.OrdSet.fst(109,4-109,48); use=FStar.OrdSet.fst(109,21-109,31)
       (Valid
        ;; def=FStar.OrdSet.fst(109,4-109,48); use=FStar.OrdSet.fst(109,21-109,31)
        (Prims.precedes
         U_zero
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_157b99e815dc43d99415725267e9c452_2
         x_157b99e815dc43d99415725267e9c452_2))
       ;; def=FStar.OrdSet.fst(109,4-109,48); use=FStar.OrdSet.fst(109,21-109,31)
       (Valid
        ;; def=FStar.OrdSet.fst(109,4-109,48); use=FStar.OrdSet.fst(109,21-109,31)
        (Prims.precedes
         U_zero
         U_zero
         (FStar.OrdSet.ordset
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_8ef5587a6264fd81b0d3cac747e5a773_1)
         (FStar.OrdSet.ordset
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_8ef5587a6264fd81b0d3cac747e5a773_1)
         @x1
         x_3963c708585e84be8cb36ae94c32dace_3)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_571723a66269abbd15ea013b9c33a2a3))
    :qid refinement_interpretation_Tm_refine_571723a66269abbd15ea013b9c33a2a3))
  :named refinement_interpretation_Tm_refine_571723a66269abbd15ea013b9c33a2a3))
; haseq for Tm_refine_571723a66269abbd15ea013b9c33a2a3
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_571723a66269abbd15ea013b9c33a2a3))
   (Valid
    (Prims.hasEq
     U_zero
     (FStar.OrdSet.ordset x_9cd1733a5204f989dbb2f01d5984df93_0 x_8ef5587a6264fd81b0d3cac747e5a773_1))))
  :named haseqTm_refine_571723a66269abbd15ea013b9c33a2a3))
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit). FStar.OrdSet.mem x (FStar.OrdSet.insert' x s) ==> p pure_result
;   ) ==>
;   Prims.hasEq (FStar.OrdSet.ordset a f) /\
;   (forall (return_val: Prims.eqtype).
;       return_val == FStar.OrdSet.ordset a f ==>
;       (forall (any_result: Prims.bool).
;           s <> FStar.OrdSet.empty == any_result ==>
;           (forall (k: Prims.pure_post Prims.unit).
;               (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;               (s <> FStar.OrdSet.empty == true ==>
;                 s <> FStar.OrdSet.empty /\
;                 (forall (any_result: FStar.OrdSet.ordset a f).
;                     s == any_result ==>
;                     (forall (any_result: FStar.OrdSet.ordset a f).
;                         FStar.OrdSet.tail s == any_result ==>
;                         (a << a \/ (f << f \/ (x << x \/ FStar.OrdSet.tail s << s))) /\
;                         (forall (return_val:
;                             s: FStar.OrdSet.ordset a f {a << a \/ (f << f \/ (x << x \/ s << s))}).
;                             return_val == FStar.OrdSet.tail s ==>
;                             FStar.OrdSet.tail s == return_val ==>
;                             (forall (pure_result: Prims.unit).
;                                 FStar.OrdSet.mem x (FStar.OrdSet.insert' x (FStar.OrdSet.tail s)) ==>
;                                 k pure_result))))) /\
;               (~(s <> FStar.OrdSet.empty = true) ==>
;                 (forall (b: Prims.bool).
;                     s <> FStar.OrdSet.empty == b ==> (forall (any_result: Prims.unit). k any_result)
;                 )))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec insert_mem’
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
   ;; def=FStar.OrdSet.fst(109,4-109,48); use=FStar.OrdSet.fst(109,4-109,48)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(109,4-109,48)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.OrdSet.fst(108,10-108,31); use=FStar.OrdSet.fst(109,4-109,48)
           (or
            label_2
            ;; def=FStar.OrdSet.fst(108,10-108,31); use=FStar.OrdSet.fst(109,4-109,48)
            (BoxBool_proj_0
             (FStar.OrdSet.mem
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_8ef5587a6264fd81b0d3cac747e5a773_1
              x_157b99e815dc43d99415725267e9c452_2
              (FStar.OrdSet.insert_
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_8ef5587a6264fd81b0d3cac747e5a773_1
               x_157b99e815dc43d99415725267e9c452_2
               x_3963c708585e84be8cb36ae94c32dace_3)))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(109,4-109,48)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(109,4-109,48)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(109,4-109,48)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(109,4-109,48)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(109,4-109,48)
      (and
       ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(109,7-109,8)
       (or
        label_3
        ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(109,7-109,8)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(109,7-109,8)
         (Prims.hasEq
          U_zero
          (FStar.OrdSet.ordset
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_8ef5587a6264fd81b0d3cac747e5a773_1))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.OrdSet.fst(109,4-109,48)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.eqtype)
           ;; def=Prims.fst(322,26-322,41); use=FStar.OrdSet.fst(109,4-109,48)
           (=
            @x1
            (FStar.OrdSet.ordset
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_8ef5587a6264fd81b0d3cac747e5a773_1)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(109,4-109,48)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.bool)
              ;; def=FStar.OrdSet.fst(109,7-109,15); use=FStar.OrdSet.fst(109,7-109,15)
              (=
               (Prims.op_disEquality
                (FStar.OrdSet.ordset
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_8ef5587a6264fd81b0d3cac747e5a773_1)
                x_3963c708585e84be8cb36ae94c32dace_3
                (FStar.OrdSet.empty
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_8ef5587a6264fd81b0d3cac747e5a773_1))
               @x2))
             ;; def=Prims.fst(368,4-368,99); use=FStar.OrdSet.fst(109,4-109,48)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (Prims.pure_post U_zero Prims.unit))
                 ;; def=Prims.fst(368,4-368,99); use=FStar.OrdSet.fst(109,4-109,48)
                 (forall ((@x4 Term))
                  (! (implies
                    ;; def=Prims.fst(368,75-368,81); use=FStar.OrdSet.fst(109,4-109,48)
                    (Valid
                     ;; def=Prims.fst(368,75-368,81); use=FStar.OrdSet.fst(109,4-109,48)
                     (ApplyTT @x0 @x4))
                    ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(109,4-109,48)
                    (Valid
                     ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(109,4-109,48)
                     (ApplyTT @x3 @x4)))
                   :weight 0
                   :pattern ((ApplyTT @x3 @x4))
                   :qid @query.5)))
                ;; def=Prims.fst(355,2-355,39); use=FStar.OrdSet.fst(109,4-109,48)
                (and
                 (implies
                  ;; def=FStar.OrdSet.fst(109,7-109,15); use=FStar.OrdSet.fst(109,7-109,15)
                  (=
                   (Prims.op_disEquality
                    (FStar.OrdSet.ordset
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_8ef5587a6264fd81b0d3cac747e5a773_1)
                    x_3963c708585e84be8cb36ae94c32dace_3
                    (FStar.OrdSet.empty
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_8ef5587a6264fd81b0d3cac747e5a773_1))
                   (BoxBool true))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(109,4-109,48)
                  (and
                   ;; def=FStar.OrdSet.fsti(39,46-39,54); use=FStar.OrdSet.fst(109,46-109,47)
                   (or
                    label_4
                    ;; def=FStar.OrdSet.fsti(39,46-39,54); use=FStar.OrdSet.fst(109,46-109,47)
                    (not
                     (=
                      x_3963c708585e84be8cb36ae94c32dace_3
                      (FStar.OrdSet.empty
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_8ef5587a6264fd81b0d3cac747e5a773_1))))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(109,4-109,48)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType
                        @x4
                        (FStar.OrdSet.ordset
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         x_8ef5587a6264fd81b0d3cac747e5a773_1))
                       ;; def=FStar.OrdSet.fsti(39,33-39,34); use=FStar.OrdSet.fst(109,4-109,48)
                       (= x_3963c708585e84be8cb36ae94c32dace_3 @x4))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(109,4-109,48)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType
                           @x5
                           (FStar.OrdSet.ordset
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            x_8ef5587a6264fd81b0d3cac747e5a773_1))
                          ;; def=FStar.OrdSet.fst(107,21-109,48); use=FStar.OrdSet.fst(109,4-109,48)
                          (=
                           (FStar.OrdSet.tail
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            x_8ef5587a6264fd81b0d3cac747e5a773_1
                            x_3963c708585e84be8cb36ae94c32dace_3)
                           @x5))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(109,4-109,48)
                         (and
                          ;; def=FStar.OrdSet.fst(107,21-109,48); use=FStar.OrdSet.fst(109,40-109,48)
                          (or
                           label_5
                           ;; def=FStar.OrdSet.fst(109,4-109,48); use=FStar.OrdSet.fst(109,40-109,48)
                           (Valid
                            ;; def=FStar.OrdSet.fst(109,4-109,48); use=FStar.OrdSet.fst(109,40-109,48)
                            (Prims.precedes
                             (U_succ U_zero)
                             (U_succ U_zero)
                             Prims.eqtype
                             Prims.eqtype
                             x_9cd1733a5204f989dbb2f01d5984df93_0
                             x_9cd1733a5204f989dbb2f01d5984df93_0))
                           ;; def=FStar.OrdSet.fst(109,4-109,48); use=FStar.OrdSet.fst(109,40-109,48)
                           (Valid
                            ;; def=FStar.OrdSet.fst(109,4-109,48); use=FStar.OrdSet.fst(109,40-109,48)
                            (Prims.precedes
                             U_zero
                             U_zero
                             (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
                             (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
                             x_8ef5587a6264fd81b0d3cac747e5a773_1
                             x_8ef5587a6264fd81b0d3cac747e5a773_1))
                           ;; def=FStar.OrdSet.fst(109,4-109,48); use=FStar.OrdSet.fst(109,40-109,48)
                           (Valid
                            ;; def=FStar.OrdSet.fst(109,4-109,48); use=FStar.OrdSet.fst(109,40-109,48)
                            (Prims.precedes
                             U_zero
                             U_zero
                             x_9cd1733a5204f989dbb2f01d5984df93_0
                             x_9cd1733a5204f989dbb2f01d5984df93_0
                             x_157b99e815dc43d99415725267e9c452_2
                             x_157b99e815dc43d99415725267e9c452_2))
                           ;; def=FStar.OrdSet.fst(109,4-109,48); use=FStar.OrdSet.fst(109,40-109,48)
                           (Valid
                            ;; def=FStar.OrdSet.fst(109,4-109,48); use=FStar.OrdSet.fst(109,40-109,48)
                            (Prims.precedes
                             U_zero
                             U_zero
                             (FStar.OrdSet.ordset
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              x_8ef5587a6264fd81b0d3cac747e5a773_1)
                             (FStar.OrdSet.ordset
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              x_8ef5587a6264fd81b0d3cac747e5a773_1)
                             (FStar.OrdSet.tail
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              x_8ef5587a6264fd81b0d3cac747e5a773_1
                              x_3963c708585e84be8cb36ae94c32dace_3)
                             x_3963c708585e84be8cb36ae94c32dace_3)))
                          ;; def=Prims.fst(322,2-322,58); use=FStar.OrdSet.fst(109,4-109,48)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 Tm_refine_571723a66269abbd15ea013b9c33a2a3)
                              ;; def=Prims.fst(322,26-322,41); use=FStar.OrdSet.fst(109,4-109,48)
                              (=
                               @x6
                               (FStar.OrdSet.tail
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                x_8ef5587a6264fd81b0d3cac747e5a773_1
                                x_3963c708585e84be8cb36ae94c32dace_3))
                              ;; def=FStar.OrdSet.fst(107,41-109,48); use=FStar.OrdSet.fst(109,4-109,48)
                              (=
                               (FStar.OrdSet.tail
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                x_8ef5587a6264fd81b0d3cac747e5a773_1
                                x_3963c708585e84be8cb36ae94c32dace_3)
                               @x6))
                             ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(109,21-109,31)
                             (forall ((@x7 Term))
                              (! (implies
                                (and
                                 (HasType @x7 Prims.unit)
                                 ;; def=FStar.OrdSet.fst(108,10-108,31); use=FStar.OrdSet.fst(109,21-109,31)
                                 (BoxBool_proj_0
                                  (FStar.OrdSet.mem
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_8ef5587a6264fd81b0d3cac747e5a773_1
                                   x_157b99e815dc43d99415725267e9c452_2
                                   (FStar.OrdSet.insert_
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_8ef5587a6264fd81b0d3cac747e5a773_1
                                    x_157b99e815dc43d99415725267e9c452_2
                                    (FStar.OrdSet.tail
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_8ef5587a6264fd81b0d3cac747e5a773_1
                                     x_3963c708585e84be8cb36ae94c32dace_3)))))
                                ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(109,21-109,31)
                                (Valid
                                 ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(109,21-109,31)
                                 (ApplyTT @x3 @x7)))
                               :qid @query.9)))
                            :qid @query.8))))
                        :qid @query.7)))
                     :qid @query.6))))
                 (implies
                  ;; def=Prims.fst(355,19-355,21); use=FStar.OrdSet.fst(109,4-109,48)
                  (not
                   ;; def=FStar.OrdSet.fst(109,7-109,15); use=FStar.OrdSet.fst(109,7-109,15)
                   (=
                    (Prims.op_disEquality
                     (FStar.OrdSet.ordset
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_8ef5587a6264fd81b0d3cac747e5a773_1)
                     x_3963c708585e84be8cb36ae94c32dace_3
                     (FStar.OrdSet.empty
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_8ef5587a6264fd81b0d3cac747e5a773_1))
                    (BoxBool true)))
                  ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(109,4-109,48)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 Prims.bool)
                      ;; def=FStar.OrdSet.fst(109,4-109,48); use=FStar.OrdSet.fst(109,4-109,48)
                      (=
                       (Prims.op_disEquality
                        (FStar.OrdSet.ordset
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         x_8ef5587a6264fd81b0d3cac747e5a773_1)
                        x_3963c708585e84be8cb36ae94c32dace_3
                        (FStar.OrdSet.empty
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         x_8ef5587a6264fd81b0d3cac747e5a773_1))
                       @x4))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(109,4-109,48)
                     (forall ((@x5 Term))
                      (! (implies
                        (HasType @x5 Prims.unit)
                        ;; def=Prims.fst(419,90-419,102); use=FStar.OrdSet.fst(109,4-109,48)
                        (Valid
                         ;; def=Prims.fst(419,90-419,102); use=FStar.OrdSet.fst(109,4-109,48)
                         (ApplyTT @x3 @x5)))
                       :qid @query.11)))
                    :qid @query.10)))))
               :qid @query.4)))
            :qid @query.3)))
         :qid @query.2))))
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

; QUERY ID: (FStar.OrdSet.insert_mem, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_BarBar (Term Term) Term)
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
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
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(24,36-24,60); use=FStar.OrdSet.fst(113,2-113,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))
  :named refinement_kinding_Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(24,36-24,60); use=FStar.OrdSet.fst(113,2-113,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.OrdSet.ordset @x2 @x3))
      ;; def=FStar.OrdSet.fst(24,51-24,58); use=FStar.OrdSet.fst(113,2-113,18)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))
  :named refinement_interpretation_Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))
; haseq for Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(24,36-24,60); use=FStar.OrdSet.fst(113,2-113,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1))))
    :qid haseqTm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))
  :named haseqTm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))
; Encoding query formula : forall (a: Prims.eqtype) (f: FStar.OrdSet.cmp a) (x: a) (s: FStar.OrdSet.ordset a f) (test: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.OrdSet.mem test (FStar.OrdSet.insert' x s) = (FStar.OrdSet.mem test s || test = x) ==>
;         p pure_result) ==>
;     FStar.OrdSet.mem test (FStar.OrdSet.insert' x []) = (FStar.OrdSet.mem test [] || test = x) /\
;     (forall (l: FStar.OrdSet.ordset a f {Cons? l}).
;         FStar.OrdSet.mem test (FStar.OrdSet.insert' x l.tl) =
;         (FStar.OrdSet.mem test l.tl || test = x) ==>
;         FStar.OrdSet.mem test (FStar.OrdSet.insert' x l) = (FStar.OrdSet.mem test l || test = x)) /\
;     (forall (pure_result: Prims.unit).
;         FStar.OrdSet.mem test (FStar.OrdSet.insert' x s) = (FStar.OrdSet.mem test s || test = x) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let insert_sub’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.OrdSet.cmp @x0))
       (HasType @x2 @x0)
       (HasType @x3 (FStar.OrdSet.ordset @x0 @x1))
       (HasType @x4 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(113,2-113,81)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.OrdSet.fst(112,10-112,61); use=FStar.OrdSet.fst(113,2-113,81)
              (or
               label_2
               ;; def=FStar.OrdSet.fst(112,10-112,61); use=FStar.OrdSet.fst(113,2-113,81)
               (=
                (FStar.OrdSet.mem @x0 @x1 @x4 (FStar.OrdSet.insert_ @x0 @x1 @x2 @x3))
                (Prims.op_BarBar (FStar.OrdSet.mem @x0 @x1 @x4 @x3) (Prims.op_Equality @x0 @x4 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(113,2-113,81)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(113,2-113,81)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(113,2-113,81)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(113,2-113,81)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.OrdSet.fst(113,2-113,81)
         (and
          ;; def=FStar.OrdSet.fst(113,29-113,78); use=FStar.OrdSet.fst(113,2-113,18)
          (or
           label_3
           ;; def=FStar.OrdSet.fst(113,29-113,78); use=FStar.OrdSet.fst(113,2-113,18)
           (=
            (FStar.OrdSet.mem @x0 @x1 @x4 (FStar.OrdSet.insert_ @x0 @x1 @x2 (Prims.Nil U_zero @x0)))
            (Prims.op_BarBar
             (FStar.OrdSet.mem @x0 @x1 @x4 (Prims.Nil U_zero @x0))
             (Prims.op_Equality @x0 @x4 @x2))))
          ;; def=FStar.OrdSet.fst(24,28-24,85); use=FStar.OrdSet.fst(113,2-113,18)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1))
              ;; def=FStar.OrdSet.fst(113,29-113,78); use=FStar.OrdSet.fst(113,2-113,18)
              (=
               (FStar.OrdSet.mem
                @x0
                @x1
                @x4
                (FStar.OrdSet.insert_ @x0 @x1 @x2 (Prims.__proj__Cons__item__tl U_zero @x0 @x6)))
               (Prims.op_BarBar
                (FStar.OrdSet.mem @x0 @x1 @x4 (Prims.__proj__Cons__item__tl U_zero @x0 @x6))
                (Prims.op_Equality @x0 @x4 @x2))))
             ;; def=FStar.OrdSet.fst(113,29-113,78); use=FStar.OrdSet.fst(113,2-113,18)
             (or
              label_4
              ;; def=FStar.OrdSet.fst(113,29-113,78); use=FStar.OrdSet.fst(113,2-113,18)
              (=
               (FStar.OrdSet.mem @x0 @x1 @x4 (FStar.OrdSet.insert_ @x0 @x1 @x2 @x6))
               (Prims.op_BarBar (FStar.OrdSet.mem @x0 @x1 @x4 @x6) (Prims.op_Equality @x0 @x4 @x2)))))
            :qid @query.3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(113,2-113,81)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 Prims.unit)
              ;; def=FStar.OrdSet.fst(113,29-113,78); use=FStar.OrdSet.fst(113,2-113,18)
              (=
               (FStar.OrdSet.mem @x0 @x1 @x4 (FStar.OrdSet.insert_ @x0 @x1 @x2 @x3))
               (Prims.op_BarBar (FStar.OrdSet.mem @x0 @x1 @x4 @x3) (Prims.op_Equality @x0 @x4 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(113,2-113,81)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(113,2-113,81)
              (ApplyTT @x5 @x6)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.OrdSet.insert_sub, 1)
; STATUS: unsat
