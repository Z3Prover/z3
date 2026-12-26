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
(declare-fun FStar.Set.disjoint (Term Term Term) Term)
(declare-fun FStar.Set.empty (Term) Term)
(declare-fun FStar.Set.equal (Term Term Term) Term)
(declare-fun FStar.Set.intersect (Term Term Term) Term)
(declare-fun FStar.Set.mem (Term Term Term) Term)
(declare-fun FStar.Set.set (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa (Term) Term)
(declare-fun Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 (Term) Term)
(declare-fun Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe (Term Term Term) Term)
(declare-fun Tm_abs_a75cec2915107c0935a4203c94bd84c7 (Term Universe Universe Term Term Term) Term)
; _: a -> Type0
(declare-fun Tm_arrow_0553650af713612dba0a4f43354e9231 (Term) Term)
; x: a -> b x
(declare-fun Tm_arrow_505f8adb466dc430d209c7de298af914 (Term Term Universe Universe) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; x: a -> bool
(declare-fun Tm_arrow_84543425b818e2d10a976186b8e8c250 (Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a94de11175d00fdbbdf07b37c09f231c (Universe Universe Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
; interpretation_Tm_arrow_0553650af713612dba0a4f43354e9231
;;; Fact-ids: Name FStar.Set.set; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fst(23,9-23,10); use=FStar.Set.fst(23,23-23,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0553650af713612dba0a4f43354e9231 @x1))
     (and
      ;; def=FStar.Set.fst(23,9-23,10); use=FStar.Set.fst(23,23-23,37)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) (Tm_type U_zero)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Set_interpretation_Tm_arrow_0553650af713612dba0a4f43354e9231.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0553650af713612dba0a4f43354e9231 @x1)))
    :qid FStar.Set_interpretation_Tm_arrow_0553650af713612dba0a4f43354e9231))
  :named FStar.Set_interpretation_Tm_arrow_0553650af713612dba0a4f43354e9231))
; interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250
;;; Fact-ids: Name FStar.Set.empty; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fst(32,11-32,12); use=FStar.Set.fst(32,24-32,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1))
     (and
      ;; def=FStar.Set.fst(32,11-32,12); use=FStar.Set.fst(32,24-32,25)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Set_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1)))
    :qid FStar.Set_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named FStar.Set_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250))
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
; Equation for FStar.Set.disjoint
;;; Fact-ids: Name FStar.Set.disjoint; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(46,4-46,12); use=FStar.Set.fsti(46,4-46,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Set.disjoint @x0 @x1 @x2)
     (FStar.Set.equal @x0 (FStar.Set.intersect @x0 @x1 @x2) (FStar.Set.empty @x0)))
    :pattern ((FStar.Set.disjoint @x0 @x1 @x2))
    :qid equation_FStar.Set.disjoint))
  :named equation_FStar.Set.disjoint))
; Equation for FStar.Set.empty
;;; Fact-ids: Name FStar.Set.empty; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fst(32,4-32,9); use=FStar.Set.fst(32,4-32,9)
  (forall ((@x0 Term))
   (! (=
     (FStar.Set.empty @x0)
     (FStar.FunctionalExtensionality.on_domain
      U_zero
      U_zero
      @x0
      (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
      (Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa @x0)))
    :pattern ((FStar.Set.empty @x0))
    :qid equation_FStar.Set.empty))
  :named equation_FStar.Set.empty))
; Equation for FStar.Set.equal
;;; Fact-ids: Name FStar.Set.equal; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fst(25,4-25,9); use=FStar.Set.fst(25,4-25,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Set.equal @x0 @x1 @x2)
     (FStar.FunctionalExtensionality.feq
      U_zero
      U_zero
      @x0
      (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
      @x1
      @x2))
    :pattern ((FStar.Set.equal @x0 @x1 @x2))
    :qid equation_FStar.Set.equal))
  :named equation_FStar.Set.equal))
; Equation for FStar.Set.intersect
;;; Fact-ids: Name FStar.Set.intersect; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fst(35,4-35,13); use=FStar.Set.fst(35,4-35,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Set.intersect @x0 @x1 @x2)
     (FStar.FunctionalExtensionality.on_domain
      U_zero
      U_zero
      @x0
      (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
      (Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe @x0 @x1 @x2)))
    :pattern ((FStar.Set.intersect @x0 @x1 @x2))
    :qid equation_FStar.Set.intersect))
  :named equation_FStar.Set.intersect))
; Equation for FStar.Set.mem
;;; Fact-ids: Name FStar.Set.mem; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fst(29,4-29,7); use=FStar.Set.fst(29,4-29,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.Set.mem @x0 @x1 @x2) (ApplyTT @x2 @x1))
    :pattern ((FStar.Set.mem @x0 @x1 @x2))
    :qid equation_FStar.Set.mem))
  :named equation_FStar.Set.mem))
; Equation for FStar.Set.set
;;; Fact-ids: Name FStar.Set.set; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fst(23,4-23,7); use=FStar.Set.fst(23,4-23,7)
  (forall ((@x0 Term))
   (! (=
     (FStar.Set.set @x0)
     (FStar.FunctionalExtensionality.restricted_t
      U_zero
      U_zero
      @x0
      (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)))
    :pattern ((FStar.Set.set @x0))
    :qid equation_FStar.Set.set))
  :named equation_FStar.Set.set))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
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
; interpretation_Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa
;;; Fact-ids: Name FStar.Set.empty; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fst(32,36-32,41); use=FStar.Set.fst(32,36-32,41)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa @x1) @x0) (BoxBool false))
    :pattern ((ApplyTT (Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa @x1) @x0))
    :qid interpretation_Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa))
  :named interpretation_Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa))
; interpretation_Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6
;;; Fact-ids: Name FStar.Set.set; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fst(23,48-23,52); use=FStar.Set.fst(23,48-23,52)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x1) @x0) Prims.bool)
    :pattern ((ApplyTT (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x1) @x0))
    :qid interpretation_Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6))
  :named interpretation_Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6))
; interpretation_Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe
;;; Fact-ids: Name FStar.Set.intersect; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fst(35,46-35,58); use=FStar.Set.fst(35,46-35,58)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe @x1 @x2 @x3) @x0)
     (Prims.op_AmpAmp (ApplyTT @x2 @x0) (ApplyTT @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe))
  :named interpretation_Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe))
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
; kinding_Tm_arrow_0553650af713612dba0a4f43354e9231
;;; Fact-ids: Name FStar.Set.set; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fst(23,9-23,10); use=FStar.Set.fst(23,23-23,37)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_0553650af713612dba0a4f43354e9231 @x0) (Tm_type (U_succ U_zero)))
    :pattern ((HasType (Tm_arrow_0553650af713612dba0a4f43354e9231 @x0) (Tm_type (U_succ U_zero))))
    :qid kinding_Tm_arrow_0553650af713612dba0a4f43354e9231))
  :named kinding_Tm_arrow_0553650af713612dba0a4f43354e9231))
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
; kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250
;;; Fact-ids: Name FStar.Set.empty; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fst(32,11-32,12); use=FStar.Set.fst(32,24-32,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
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
; Lemma: FStar.Set.lemma_equal_elim
;;; Fact-ids: Name FStar.Set.lemma_equal_elim; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0))
      ;; def=FStar.Set.fsti(105,14-105,27); use=FStar.Set.fst(51,4-51,20)
      (Valid
       ;; def=FStar.Set.fsti(105,14-105,27); use=FStar.Set.fst(51,4-51,20)
       (FStar.Set.equal @x0 @x1 @x2)))
     ;; def=FStar.Set.fsti(106,14-106,24); use=FStar.Set.fst(51,4-51,20)
     (= @x1 @x2))
    :pattern ((FStar.Set.equal @x0 @x1 @x2))
    :qid lemma_FStar.Set.lemma_equal_elim))
  :named lemma_FStar.Set.lemma_equal_elim))
; Lemma: FStar.Set.lemma_equal_intro
;;; Fact-ids: Name FStar.Set.lemma_equal_intro; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0))
      ;; def=FStar.Set.fsti(100,15-100,46); use=FStar.Set.fst(50,4-50,21)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x0)
         ;; def=FStar.Set.fsti(100,26-100,45); use=FStar.Set.fst(50,4-50,21)
         (= (FStar.Set.mem @x0 @x3 @x1) (FStar.Set.mem @x0 @x3 @x2)))
        :qid lemma_FStar.Set.lemma_equal_intro.1)))
     ;; def=FStar.Set.fsti(101,13-101,26); use=FStar.Set.fst(50,4-50,21)
     (Valid
      ;; def=FStar.Set.fsti(101,13-101,26); use=FStar.Set.fst(50,4-50,21)
      (FStar.Set.equal @x0 @x1 @x2)))
    :pattern ((FStar.Set.equal @x0 @x1 @x2))
    :qid lemma_FStar.Set.lemma_equal_intro))
  :named lemma_FStar.Set.lemma_equal_intro))
; Lemma: FStar.Set.lemma_equal_refl
;;; Fact-ids: Name FStar.Set.lemma_equal_refl; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0))
      ;; def=FStar.Set.fsti(110,14-110,24); use=FStar.Set.fst(52,4-52,20)
      (= @x1 @x2))
     ;; def=FStar.Set.fsti(111,14-111,27); use=FStar.Set.fst(52,4-52,20)
     (Valid
      ;; def=FStar.Set.fsti(111,14-111,27); use=FStar.Set.fst(52,4-52,20)
      (FStar.Set.equal @x0 @x1 @x2)))
    :pattern ((FStar.Set.equal @x0 @x1 @x2))
    :qid lemma_FStar.Set.lemma_equal_refl))
  :named lemma_FStar.Set.lemma_equal_refl))
; Lemma: FStar.Set.mem_empty
;;; Fact-ids: Name FStar.Set.mem_empty; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0))
     (not (BoxBool_proj_0 (FStar.Set.mem @x0 @x1 (FStar.Set.empty @x0)))))
    :pattern ((FStar.Set.mem @x0 @x1 (FStar.Set.empty @x0)))
    :qid lemma_FStar.Set.mem_empty))
  :named lemma_FStar.Set.mem_empty))
; Lemma: FStar.Set.mem_intersect
;;; Fact-ids: Name FStar.Set.mem_intersect; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 @x0)
      (HasType @x2 (FStar.Set.set @x0))
      (HasType @x3 (FStar.Set.set @x0)))
     ;; def=FStar.Set.fsti(76,12-76,62); use=FStar.Set.fst(43,4-43,17)
     (=
      (FStar.Set.mem @x0 @x1 (FStar.Set.intersect @x0 @x2 @x3))
      (Prims.op_AmpAmp (FStar.Set.mem @x0 @x1 @x2) (FStar.Set.mem @x0 @x1 @x3))))
    :pattern ((FStar.Set.mem @x0 @x1 (FStar.Set.intersect @x0 @x2 @x3)))
    :qid lemma_FStar.Set.mem_intersect))
  :named lemma_FStar.Set.mem_intersect))
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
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
;;; Fact-ids: Name FStar.Set.disjoint; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(46,4-46,12); use=FStar.Set.fsti(46,4-46,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0)))
     (HasType (FStar.Set.disjoint @x0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Set.disjoint @x0 @x1 @x2))
    :qid typing_FStar.Set.disjoint))
  :named typing_FStar.Set.disjoint))
; free var typing
;;; Fact-ids: Name FStar.Set.empty; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fst(32,4-32,9); use=FStar.Set.fst(32,4-32,9)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.eqtype) (HasType (FStar.Set.empty @x0) (FStar.Set.set @x0)))
    :pattern ((FStar.Set.empty @x0))
    :qid typing_FStar.Set.empty))
  :named typing_FStar.Set.empty))
; free var typing
;;; Fact-ids: Name FStar.Set.equal; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fst(25,4-25,9); use=FStar.Set.fst(25,4-25,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0)))
     (HasType (FStar.Set.equal @x0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Set.equal @x0 @x1 @x2))
    :qid typing_FStar.Set.equal))
  :named typing_FStar.Set.equal))
; free var typing
;;; Fact-ids: Name FStar.Set.intersect; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fst(35,4-35,13); use=FStar.Set.fst(35,4-35,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0)))
     (HasType (FStar.Set.intersect @x0 @x1 @x2) (FStar.Set.set @x0)))
    :pattern ((FStar.Set.intersect @x0 @x1 @x2))
    :qid typing_FStar.Set.intersect))
  :named typing_FStar.Set.intersect))
; free var typing
;;; Fact-ids: Name FStar.Set.mem; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fst(29,4-29,7); use=FStar.Set.fst(29,4-29,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (FStar.Set.set @x0)))
     (HasType (FStar.Set.mem @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Set.mem @x0 @x1 @x2))
    :qid typing_FStar.Set.mem))
  :named typing_FStar.Set.mem))
; free var typing
;;; Fact-ids: Name FStar.Set.set; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fst(23,4-23,7); use=FStar.Set.fst(23,4-23,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.eqtype) (HasType (FStar.Set.set @x0) (Tm_type U_zero)))
    :pattern ((FStar.Set.set @x0))
    :qid typing_FStar.Set.set))
  :named typing_FStar.Set.set))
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
; typing_Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa
;;; Fact-ids: Name FStar.Set.empty; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fst(32,36-32,41); use=FStar.Set.fst(32,36-32,41)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa @x0)
     (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
    :pattern ((Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa @x0))
    :qid typing_Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa))
  :named typing_Tm_abs_127f4bac4ee3e4017241bd48c0dd39aa))
; typing_Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6
;;; Fact-ids: Name FStar.Set.set; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fst(23,48-23,52); use=FStar.Set.fst(23,48-23,52)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0)
     (Tm_arrow_0553650af713612dba0a4f43354e9231 @x0))
    :pattern ((Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6 @x0))
    :qid typing_Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6))
  :named typing_Tm_abs_2e1ef9afcfc2b091629820c5dfb5c5b6))
; typing_Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe
;;; Fact-ids: Name FStar.Set.intersect; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fst(35,46-35,58); use=FStar.Set.fst(35,46-35,58)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe @x0 @x1 @x2)
     (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
    :pattern ((Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe @x0 @x1 @x2))
    :qid typing_Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe))
  :named typing_Tm_abs_a09f455c8cc47cf8e03e6c1bc41f63fe))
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
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_9831b0bcde60985f0ade6ebbf8411dbc (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Set.fst(59,16-59,50); use=FStar.Set.fst(59,1-60,32)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_9831b0bcde60985f0ade6ebbf8411dbc @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_9831b0bcde60985f0ade6ebbf8411dbc @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9831b0bcde60985f0ade6ebbf8411dbc))
  :named refinement_kinding_Tm_refine_9831b0bcde60985f0ade6ebbf8411dbc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Set.fst(59,16-59,50); use=FStar.Set.fst(59,1-60,32)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9831b0bcde60985f0ade6ebbf8411dbc @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Set.fst(59,1-60,32)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Set.fst(59,1-60,32)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.unit)
           ;; def=FStar.Set.fst(59,22-59,50); use=FStar.Set.fst(59,1-60,32)
           (not
            ;; def=FStar.Set.fst(59,24-59,49); use=FStar.Set.fst(59,1-60,32)
            (BoxBool_proj_0 (FStar.Set.mem @x2 @x3 (FStar.Set.intersect @x2 @x4 @x5)))))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Set.fst(59,1-60,32)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Set.fst(59,1-60,32)
           (= @x6 @x1)))
         :qid refinement_interpretation_Tm_refine_9831b0bcde60985f0ade6ebbf8411dbc.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9831b0bcde60985f0ade6ebbf8411dbc @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_9831b0bcde60985f0ade6ebbf8411dbc))
  :named refinement_interpretation_Tm_refine_9831b0bcde60985f0ade6ebbf8411dbc))
; haseq for Tm_refine_9831b0bcde60985f0ade6ebbf8411dbc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Set.fst(59,16-59,50); use=FStar.Set.fst(59,1-60,32)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9831b0bcde60985f0ade6ebbf8411dbc @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_9831b0bcde60985f0ade6ebbf8411dbc @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_9831b0bcde60985f0ade6ebbf8411dbc))
  :named haseqTm_refine_9831b0bcde60985f0ade6ebbf8411dbc))
; x: a -> Lemma (ensures ~(mem x (intersect s1 s2)))
(declare-fun Tm_arrow_906141bbd362ba647375a91daa3ad2a3 (Term Term Term) Term)
; kinding_Tm_arrow_906141bbd362ba647375a91daa3ad2a3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Set.fst(54,26-59,50); use=FStar.Set.fst(59,1-60,32)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_906141bbd362ba647375a91daa3ad2a3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_906141bbd362ba647375a91daa3ad2a3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_906141bbd362ba647375a91daa3ad2a3))
  :named kinding_Tm_arrow_906141bbd362ba647375a91daa3ad2a3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Set.fst(54,26-59,50); use=FStar.Set.fst(59,1-60,32)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_906141bbd362ba647375a91daa3ad2a3 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_906141bbd362ba647375a91daa3ad2a3 @x2 @x3 @x4)))
    :qid FStar.Set_pre_typing_Tm_arrow_906141bbd362ba647375a91daa3ad2a3))
  :named FStar.Set_pre_typing_Tm_arrow_906141bbd362ba647375a91daa3ad2a3))
; interpretation_Tm_arrow_906141bbd362ba647375a91daa3ad2a3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Set.fst(54,26-59,50); use=FStar.Set.fst(59,1-60,32)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_906141bbd362ba647375a91daa3ad2a3 @x1 @x2 @x3))
     (and
      ;; def=FStar.Set.fst(54,26-59,50); use=FStar.Set.fst(59,1-60,32)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_9831b0bcde60985f0ade6ebbf8411dbc @x1 @x4 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Set_interpretation_Tm_arrow_906141bbd362ba647375a91daa3ad2a3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_906141bbd362ba647375a91daa3ad2a3 @x1 @x2 @x3)))
    :qid FStar.Set_interpretation_Tm_arrow_906141bbd362ba647375a91daa3ad2a3))
  :named FStar.Set_interpretation_Tm_arrow_906141bbd362ba647375a91daa3ad2a3))
; Encoding query formula : forall (a: Prims.eqtype) (s1: FStar.Set.set a) (s2: FStar.Set.set a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Set.disjoint s1 s2 /\
;     (forall (pure_result: Prims.unit).
;         (forall (x: a). {:pattern FStar.Set.mem x s1\/FStar.Set.mem x s2}
;             FStar.Set.mem x s1 ==> ~(FStar.Set.mem x s2)) ==>
;         p pure_result) ==>
;     (forall (x: a).
;         (* - Could not prove post-condition *)
;         forall (p: Prims.pure_post Prims.unit).
;           (forall (pure_result: Prims.unit).
;               ~(FStar.Set.mem x (FStar.Set.intersect s1 s2)) ==> p pure_result) ==>
;           (forall (any_result: Prims.unit). p any_result)) /\
;     (forall (any_result:
;         (x: a -> FStar.Pervasives.Lemma (ensures ~(FStar.Set.mem x (FStar.Set.intersect s1 s2)))))
;         (pure_result: Prims.unit).
;         (forall (x: a). ~(FStar.Set.mem x (FStar.Set.intersect s1 s2))) ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let disjoint_not_in_both’
(push) ;; push{0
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
       (HasType @x1 (FStar.Set.set @x0))
       (HasType @x2 (FStar.Set.set @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Set.fst(56,14-56,30); use=FStar.Set.fst(59,1-60,32)
          (Valid
           ;; def=FStar.Set.fst(56,14-56,30); use=FStar.Set.fst(59,1-60,32)
           (FStar.Set.disjoint @x0 @x1 @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Set.fst(59,1-60,32)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Set.fst(57,13-57,88); use=FStar.Set.fst(59,1-60,32)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 @x0)
                  ;; def=FStar.Set.fst(57,63-57,71); use=FStar.Set.fst(59,1-60,32)
                  (BoxBool_proj_0 (FStar.Set.mem @x0 @x5 @x1)))
                 ;; def=FStar.Set.fst(57,76-57,87); use=FStar.Set.fst(59,1-60,32)
                 (or
                  label_2
                  ;; def=FStar.Set.fst(57,76-57,87); use=FStar.Set.fst(59,1-60,32)
                  (not
                   ;; def=FStar.Set.fst(57,77-57,87); use=FStar.Set.fst(59,1-60,32)
                   (BoxBool_proj_0 (FStar.Set.mem @x0 @x5 @x2)))))
                :pattern ((FStar.Set.mem @x0 @x5 @x1))
                :pattern ((FStar.Set.mem @x0 @x5 @x2))
                :qid @query.3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Set.fst(59,1-60,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Set.fst(59,1-60,32)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Set.fst(59,1-60,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Set.fst(59,1-60,32)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Set.fst(59,1-60,32)
         (and
          ;; def=FStar.Set.fst(59,1-60,32); use=FStar.Set.fst(59,1-60,32)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 @x0)
             ;; def=Prims.fst(373,4-373,44); use=FStar.Set.fst(59,1-60,32)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 (Prims.pure_post U_zero Prims.unit))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Set.fst(59,53-59,55)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (or label_3 (HasType @x6 Prims.unit))
                     ;; def=FStar.Set.fst(59,22-59,50); use=FStar.Set.fst(59,53-59,55)
                     (or
                      label_4
                      ;; def=FStar.Set.fst(59,22-59,50); use=FStar.Set.fst(59,53-59,55)
                      (not
                       ;; def=FStar.Set.fst(59,24-59,49); use=FStar.Set.fst(59,53-59,55)
                       (BoxBool_proj_0 (FStar.Set.mem @x0 @x4 (FStar.Set.intersect @x0 @x1 @x2))))))
                    ;; def=Prims.fst(409,83-409,96); use=FStar.Set.fst(59,53-59,55)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Set.fst(59,53-59,55)
                     (ApplyTT @x5 @x6)))
                   :pattern
                    (;; def=Prims.fst(409,83-409,96); use=FStar.Set.fst(59,53-59,55)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Set.fst(59,53-59,55)
                      (ApplyTT @x5 @x6)))
                   :qid @query.6)))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Set.fst(59,1-60,32)
                (forall ((@x6 Term))
                 (! (implies
                   (HasType @x6 Prims.unit)
                   ;; def=Prims.fst(419,90-419,102); use=FStar.Set.fst(59,1-60,32)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.Set.fst(59,1-60,32)
                    (ApplyTT @x5 @x6)))
                  :qid @query.7)))
               :qid @query.5)))
            :qid @query.4))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Set.fst(59,1-60,32)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (Tm_arrow_906141bbd362ba647375a91daa3ad2a3 @x0 @x1 @x2))
             ;; def=Prims.fst(409,36-409,97); use=FStar.Set.fst(60,18-60,30)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.unit)
                 ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.Set.fst(60,18-60,30)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 @x0)
                    ;; def=FStar.Set.fst(59,22-59,50); use=FStar.Set.fst(60,18-60,30)
                    (not
                     ;; def=FStar.Set.fst(59,24-59,49); use=FStar.Set.fst(60,18-60,30)
                     (BoxBool_proj_0 (FStar.Set.mem @x0 @x6 (FStar.Set.intersect @x0 @x1 @x2)))))
                   :qid @query.10)))
                ;; def=Prims.fst(409,83-409,96); use=FStar.Set.fst(60,18-60,30)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=FStar.Set.fst(60,18-60,30)
                 (ApplyTT @x3 @x5)))
               :qid @query.9)))
            :qid @query.8))))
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

; QUERY ID: (FStar.Set.disjoint_not_in_both, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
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
;;; Fact-ids: Name Prims.guard_free; Namespace Prims
(assert
 (! ;; def=Prims.fst(312,5-312,15); use=Prims.fst(312,5-312,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.guard_free @x0) Prims.prop))
    :pattern ((Prims.guard_free @x0))
    :qid typing_Prims.guard_free))
  :named typing_Prims.guard_free))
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
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; l : Prims.list a (Prims.list a)
(declare-fun x_b7e5de572d8603e64ece0cd9fa03750b_1 () Term)
; binder_x_b7e5de572d8603e64ece0cd9fa03750b_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_b7e5de572d8603e64ece0cd9fa03750b_1
   (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_b7e5de572d8603e64ece0cd9fa03750b_1))
(declare-fun Tm_refine_dec52da308654e96a68ebbda1da2ce11 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Set.fsti(122,18-125,47); use=FStar.Set.fsti(122,18-125,47)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_dec52da308654e96a68ebbda1da2ce11))
  :named refinement_kinding_Tm_refine_dec52da308654e96a68ebbda1da2ce11))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Set.fsti(122,18-125,47); use=FStar.Set.fsti(122,18-125,47)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.Set.fsti(122,18-125,47); use=FStar.Set.fsti(122,18-125,47)
      ;; def=FStar.Set.fsti(122,18-125,47); use=FStar.Set.fsti(122,18-125,47)
      (or
       ;; def=FStar.Set.fsti(123,2-125,47); use=FStar.Set.fsti(123,2-125,47)
       (Valid
        ;; def=FStar.Set.fsti(123,2-125,47); use=FStar.Set.fsti(123,2-125,47)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         @x2
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.Set.fsti(122,18-125,47); use=FStar.Set.fsti(122,18-125,47)
       (and
        ;; def=FStar.Set.fsti(122,18-122,19); use=FStar.Set.fsti(122,18-122,19)
        (Valid
         ;; def=FStar.Set.fsti(122,18-122,19); use=FStar.Set.fsti(122,18-122,19)
         (Prims.op_Equals_Equals_Equals
          (U_succ U_zero)
          Prims.eqtype
          Prims.eqtype
          @x2
          x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.Set.fsti(123,2-125,47); use=FStar.Set.fsti(123,2-125,47)
        (Valid
         ;; def=FStar.Set.fsti(123,2-125,47); use=FStar.Set.fsti(123,2-125,47)
         (Prims.precedes
          U_zero
          U_zero
          (Prims.list U_zero @x2)
          (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
          @x1
          x_b7e5de572d8603e64ece0cd9fa03750b_1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x2)))
    :qid refinement_interpretation_Tm_refine_dec52da308654e96a68ebbda1da2ce11))
  :named refinement_interpretation_Tm_refine_dec52da308654e96a68ebbda1da2ce11))
; haseq for Tm_refine_dec52da308654e96a68ebbda1da2ce11
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Set.fsti(122,18-125,47); use=FStar.Set.fsti(122,18-125,47)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x0)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x0))))
    :qid haseqTm_refine_dec52da308654e96a68ebbda1da2ce11))
  :named haseqTm_refine_dec52da308654e96a68ebbda1da2ce11))
(declare-fun FStar.Set.as_set_ (Term Term) Term)

; l: list a {a << a \/ a === a /\ l << l} -> set a
(declare-fun Tm_arrow_86e90cbfcd285d49396536831cef99e6 () Term)
; kinding_Tm_arrow_86e90cbfcd285d49396536831cef99e6
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_86e90cbfcd285d49396536831cef99e6 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_86e90cbfcd285d49396536831cef99e6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Set.fsti(122,18-125,47); use=FStar.Set.fsti(122,18-125,47)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_86e90cbfcd285d49396536831cef99e6)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_86e90cbfcd285d49396536831cef99e6))
    :qid FStar.Set_pre_typing_Tm_arrow_86e90cbfcd285d49396536831cef99e6))
  :named FStar.Set_pre_typing_Tm_arrow_86e90cbfcd285d49396536831cef99e6))
; interpretation_Tm_arrow_86e90cbfcd285d49396536831cef99e6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Set.fsti(122,18-125,47); use=FStar.Set.fsti(122,18-125,47)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_86e90cbfcd285d49396536831cef99e6)
     (and
      ;; def=FStar.Set.fsti(122,18-125,47); use=FStar.Set.fsti(122,18-125,47)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) (FStar.Set.set @x1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.Set_interpretation_Tm_arrow_86e90cbfcd285d49396536831cef99e6.1))
      (IsTotFun @x0)
      ;; def=FStar.Set.fsti(122,18-125,47); use=FStar.Set.fsti(122,18-125,47)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Set_interpretation_Tm_arrow_86e90cbfcd285d49396536831cef99e6.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_86e90cbfcd285d49396536831cef99e6))
    :qid FStar.Set_interpretation_Tm_arrow_86e90cbfcd285d49396536831cef99e6))
  :named FStar.Set_interpretation_Tm_arrow_86e90cbfcd285d49396536831cef99e6))
(declare-fun FStar.Set.as_set_@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Set.fsti(122,8-122,15); use=FStar.Set.fsti(122,8-122,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT FStar.Set.as_set_@tok @x0) @x1) (FStar.Set.as_set_ @x0 @x1))
    :pattern ((ApplyTT (ApplyTT FStar.Set.as_set_@tok @x0) @x1))
    :qid token_correspondence_FStar.Set.as_set_))
  :named token_correspondence_FStar.Set.as_set_))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Set.fsti(122,8-122,15); use=FStar.Set.fsti(122,8-122,15)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.Set.as_set_@tok Tm_arrow_86e90cbfcd285d49396536831cef99e6))
     ;; def=FStar.Set.fsti(122,8-122,15); use=FStar.Set.fsti(122,8-122,15)
     (forall ((@x1 Term) (@x2 Term))
      (! (= (ApplyTT (ApplyTT FStar.Set.as_set_@tok @x1) @x2) (FStar.Set.as_set_ @x1 @x2))
       :pattern ((FStar.Set.as_set_ @x1 @x2))
       :qid function_token_typing_FStar.Set.as_set_.1)))
    :pattern ((ApplyTT @x0 FStar.Set.as_set_@tok))
    :qid function_token_typing_FStar.Set.as_set_))
  :named function_token_typing_FStar.Set.as_set_))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Set.fsti(122,8-122,15); use=FStar.Set.fsti(122,8-122,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (Tm_refine_dec52da308654e96a68ebbda1da2ce11 @x0)))
     (HasType (FStar.Set.as_set_ @x0 @x1) (FStar.Set.set @x0)))
    :pattern ((FStar.Set.as_set_ @x0 @x1))
    :qid typing_FStar.Set.as_set_))
  :named typing_FStar.Set.as_set_))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (FStar.Set.set a)).
;   (forall (x: FStar.Set.set a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==> (forall (b: a) (b: Prims.list a). l == b :: b ==> a << a \/ b << l))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec as_set'’
(push) ;; push{0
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
       (HasType @x0 (Prims.pure_post U_zero (FStar.Set.set x_9cd1733a5204f989dbb2f01d5984df93_0)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.Set.fsti(123,2-125,47)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.Set.fsti(123,2-125,47)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.Set.fsti(123,2-125,47)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Set.fsti(123,2-125,47)
      (and
       (implies
        ;; def=FStar.Set.fsti(122,29-122,30); use=FStar.Set.fsti(123,8-123,9)
        (and
         ;; def=FStar.Set.fsti(122,29-122,30); use=FStar.Set.fsti(123,8-123,9)
         (not
          ;; def=FStar.Set.fsti(122,29-122,30); use=FStar.Set.fsti(123,8-123,9)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_1)))
         ;; def=FStar.Set.fsti(122,29-122,30); use=FStar.Set.fsti(123,8-123,9)
         (not
          ;; def=FStar.Set.fsti(122,29-122,30); use=FStar.Set.fsti(123,8-123,9)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_b7e5de572d8603e64ece0cd9fa03750b_1))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.Set.fsti(123,2-125,47)
        (not
         ;; def=FStar.Set.fsti(122,29-122,30); use=FStar.Set.fsti(123,8-123,9)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           U_zero
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_b7e5de572d8603e64ece0cd9fa03750b_1)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.Set.fsti(123,2-125,47)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=Prims.fst(381,28-381,49); use=FStar.Set.fsti(123,2-125,47)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
               ;; def=FStar.Set.fsti(122,29-125,10); use=FStar.Set.fsti(123,8-125,10)
               (=
                x_b7e5de572d8603e64ece0cd9fa03750b_1
                (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2)))
              ;; def=FStar.Set.fsti(122,18-125,47); use=FStar.Set.fsti(125,44-125,46)
              (or
               label_2
               ;; def=FStar.Set.fsti(123,2-125,47); use=FStar.Set.fsti(125,44-125,46)
               (Valid
                ;; def=FStar.Set.fsti(123,2-125,47); use=FStar.Set.fsti(125,44-125,46)
                (Prims.precedes
                 (U_succ U_zero)
                 (U_succ U_zero)
                 Prims.eqtype
                 Prims.eqtype
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_9cd1733a5204f989dbb2f01d5984df93_0))
               ;; def=FStar.Set.fsti(123,2-125,47); use=FStar.Set.fsti(125,44-125,46)
               (Valid
                ;; def=FStar.Set.fsti(123,2-125,47); use=FStar.Set.fsti(125,44-125,46)
                (Prims.precedes
                 U_zero
                 U_zero
                 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                 @x2
                 x_b7e5de572d8603e64ece0cd9fa03750b_1))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Set.as_set', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Set.subset (Term Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Tm_abs_5b1f371e98b901f88ae9ec33423de3b1 (Term Term Term) Term)
; x: a -> Prims.GTot prop
(declare-fun Tm_arrow_81e65de2755319ee661cc1adc7d951e3 (Term) Term)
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
; Equation for FStar.Set.subset
;;; Fact-ids: Name FStar.Set.subset; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(49,4-49,10); use=FStar.Set.fsti(49,4-49,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Set.subset @x0 @x1 @x2)
     (Prims.l_Forall U_zero @x0 (Tm_abs_5b1f371e98b901f88ae9ec33423de3b1 @x0 @x1 @x2)))
    :pattern ((FStar.Set.subset @x0 @x1 @x2))
    :qid defn_equation_FStar.Set.subset))
  :named defn_equation_FStar.Set.subset))
; Equation for FStar.Set.subset
;;; Fact-ids: Name FStar.Set.subset; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(49,4-49,10); use=FStar.Set.fsti(49,4-49,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.Set.subset @x0 @x1 @x2))
     ;; def=FStar.Set.fsti(50,2-50,33); use=FStar.Set.fsti(50,2-50,33)
     (forall ((@x3 Term))
      (! (implies
        (and
         (HasType @x3 @x0)
         ;; def=FStar.Set.fsti(50,12-50,20); use=FStar.Set.fsti(50,12-50,20)
         (BoxBool_proj_0 (FStar.Set.mem @x0 @x3 @x1)))
        ;; def=FStar.Set.fsti(50,25-50,33); use=FStar.Set.fsti(50,25-50,33)
        (BoxBool_proj_0 (FStar.Set.mem @x0 @x3 @x2)))
       :qid equation_FStar.Set.subset.1)))
    :pattern ((FStar.Set.subset @x0 @x1 @x2))
    :qid equation_FStar.Set.subset))
  :named equation_FStar.Set.subset))
; interpretation_Tm_abs_5b1f371e98b901f88ae9ec33423de3b1
;;; Fact-ids: Name FStar.Set.subset; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(50,2-50,33); use=FStar.Set.fsti(50,2-50,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_5b1f371e98b901f88ae9ec33423de3b1 @x1 @x2 @x3) @x0)
     (Prims.l_imp (Prims.b2t (FStar.Set.mem @x1 @x0 @x2)) (Prims.b2t (FStar.Set.mem @x1 @x0 @x3))))
    :pattern ((ApplyTT (Tm_abs_5b1f371e98b901f88ae9ec33423de3b1 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_5b1f371e98b901f88ae9ec33423de3b1))
  :named interpretation_Tm_abs_5b1f371e98b901f88ae9ec33423de3b1))
; kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: Name FStar.Set.subset; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(49,13-49,14); use=FStar.Set.fsti(49,31-50,10)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Set.subset; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(50,2-50,33); use=FStar.Set.fsti(50,2-50,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_5b1f371e98b901f88ae9ec33423de3b1 @x0 @x1 @x2)))
     ;; def=FStar.Set.fsti(50,2-50,33); use=FStar.Set.fsti(50,2-50,33)
     (forall ((@x3 Term))
      (! (implies
        (and
         (HasType @x3 @x0)
         ;; def=FStar.Set.fsti(50,12-50,20); use=FStar.Set.fsti(50,12-50,20)
         (BoxBool_proj_0 (FStar.Set.mem @x0 @x3 @x1)))
        ;; def=FStar.Set.fsti(50,25-50,33); use=FStar.Set.fsti(50,25-50,33)
        (BoxBool_proj_0 (FStar.Set.mem @x0 @x3 @x2)))
       :qid l_quant_interp_02341b27ac3126977682f73d9fd4ca7c.1)))
    :pattern
     ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_5b1f371e98b901f88ae9ec33423de3b1 @x0 @x1 @x2))))
    :qid l_quant_interp_02341b27ac3126977682f73d9fd4ca7c))
  :named l_quant_interp_02341b27ac3126977682f73d9fd4ca7c))
; Lemma: FStar.Set.disjoint_not_in_both
;;; Fact-ids: Name FStar.Set.disjoint_not_in_both; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0))
      ;; def=FStar.Set.fsti(116,16-116,32); use=FStar.Set.fst(54,4-54,24)
      (Valid
       ;; def=FStar.Set.fsti(116,16-116,32); use=FStar.Set.fst(54,4-54,24)
       (FStar.Set.disjoint @x0 @x1 @x2)))
     ;; def=FStar.Set.fsti(117,15-117,90); use=FStar.Set.fst(54,4-54,24)
     (forall ((@x3 Term))
      (! (implies
        (and
         (HasType @x3 @x0)
         ;; def=FStar.Set.fsti(117,65-117,73); use=FStar.Set.fst(54,4-54,24)
         (BoxBool_proj_0 (FStar.Set.mem @x0 @x3 @x1)))
        ;; def=FStar.Set.fsti(117,78-117,89); use=FStar.Set.fst(54,4-54,24)
        (not
         ;; def=FStar.Set.fsti(117,79-117,89); use=FStar.Set.fst(54,4-54,24)
         (BoxBool_proj_0 (FStar.Set.mem @x0 @x3 @x2))))
       :pattern ((FStar.Set.mem @x0 @x3 @x1))
       :pattern ((FStar.Set.mem @x0 @x3 @x2))
       :qid lemma_FStar.Set.disjoint_not_in_both.1)))
    :pattern ((FStar.Set.disjoint @x0 @x1 @x2))
    :qid lemma_FStar.Set.disjoint_not_in_both))
  :named lemma_FStar.Set.disjoint_not_in_both))
; Lemma: FStar.Set.mem_subset
;;; Fact-ids: Name FStar.Set.mem_subset; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0))
      ;; def=FStar.Set.fsti(89,13-89,46); use=FStar.Set.fst(46,4-46,14)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 @x0)
          ;; def=FStar.Set.fsti(89,24-89,32); use=FStar.Set.fst(46,4-46,14)
          (BoxBool_proj_0 (FStar.Set.mem @x0 @x3 @x1)))
         ;; def=FStar.Set.fsti(89,37-89,45); use=FStar.Set.fst(46,4-46,14)
         (BoxBool_proj_0 (FStar.Set.mem @x0 @x3 @x2)))
        :qid lemma_FStar.Set.mem_subset.1)))
     ;; def=FStar.Set.fsti(90,12-90,26); use=FStar.Set.fst(46,4-46,14)
     (Valid
      ;; def=FStar.Set.fsti(90,12-90,26); use=FStar.Set.fst(46,4-46,14)
      (FStar.Set.subset @x0 @x1 @x2)))
    :pattern ((FStar.Set.subset @x0 @x1 @x2))
    :qid lemma_FStar.Set.mem_subset))
  :named lemma_FStar.Set.mem_subset))
; Lemma: FStar.Set.subset_mem
;;; Fact-ids: Name FStar.Set.subset_mem; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0))
      ;; def=FStar.Set.fsti(94,13-94,27); use=FStar.Set.fst(47,4-47,14)
      (Valid
       ;; def=FStar.Set.fsti(94,13-94,27); use=FStar.Set.fst(47,4-47,14)
       (FStar.Set.subset @x0 @x1 @x2)))
     ;; def=FStar.Set.fsti(95,12-95,45); use=FStar.Set.fst(47,4-47,14)
     (forall ((@x3 Term))
      (! (implies
        (and
         (HasType @x3 @x0)
         ;; def=FStar.Set.fsti(95,23-95,31); use=FStar.Set.fst(47,4-47,14)
         (BoxBool_proj_0 (FStar.Set.mem @x0 @x3 @x1)))
        ;; def=FStar.Set.fsti(95,36-95,44); use=FStar.Set.fst(47,4-47,14)
        (BoxBool_proj_0 (FStar.Set.mem @x0 @x3 @x2)))
       :qid lemma_FStar.Set.subset_mem.1)))
    :pattern ((FStar.Set.subset @x0 @x1 @x2))
    :qid lemma_FStar.Set.subset_mem))
  :named lemma_FStar.Set.subset_mem))
; free var typing
;;; Fact-ids: Name FStar.Set.subset; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(49,4-49,10); use=FStar.Set.fsti(49,4-49,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0)))
     (HasType (FStar.Set.subset @x0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Set.subset @x0 @x1 @x2))
    :qid typing_FStar.Set.subset))
  :named typing_FStar.Set.subset))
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
; typing_Tm_abs_5b1f371e98b901f88ae9ec33423de3b1
;;; Fact-ids: Name FStar.Set.subset; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(50,2-50,33); use=FStar.Set.fsti(50,2-50,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_5b1f371e98b901f88ae9ec33423de3b1 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_5b1f371e98b901f88ae9ec33423de3b1 @x0 @x1 @x2))
    :qid typing_Tm_abs_5b1f371e98b901f88ae9ec33423de3b1))
  :named typing_Tm_abs_5b1f371e98b901f88ae9ec33423de3b1))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype) (s1: FStar.Set.set a) (s2: FStar.Set.set a) (s3: FStar.Set.set a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Set.disjoint s1 s2 /\ FStar.Set.subset s3 s1 /\
;     (forall (pure_result: Prims.unit). FStar.Set.disjoint s3 s2 ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_disjoint_subset’
(push) ;; push{0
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.Set.set @x0))
       (HasType @x2 (FStar.Set.set @x0))
       (HasType @x3 (FStar.Set.set @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Set.fsti(131,21-131,35); use=FStar.Set.fsti(133,4-133,6)
          (Valid
           ;; def=FStar.Set.fsti(131,21-131,35); use=FStar.Set.fsti(133,4-133,6)
           (FStar.Set.disjoint @x0 @x1 @x2))
          ;; def=FStar.Set.fsti(131,39-131,51); use=FStar.Set.fsti(133,4-133,6)
          (Valid
           ;; def=FStar.Set.fsti(131,39-131,51); use=FStar.Set.fsti(133,4-133,6)
           (FStar.Set.subset @x0 @x3 @x1))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Set.fsti(133,4-133,6)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Set.fsti(132,20-132,36); use=FStar.Set.fsti(133,4-133,6)
              (or
               label_2
               ;; def=FStar.Set.fsti(132,20-132,36); use=FStar.Set.fsti(133,4-133,6)
               (Valid
                ;; def=FStar.Set.fsti(132,20-132,36); use=FStar.Set.fsti(133,4-133,6)
                (FStar.Set.disjoint @x0 @x3 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Set.fsti(133,4-133,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Set.fsti(133,4-133,6)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Set.fsti(133,4-133,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Set.fsti(133,4-133,6)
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

; QUERY ID: (FStar.Set.lemma_disjoint_subset, 1)
; STATUS: unsat
