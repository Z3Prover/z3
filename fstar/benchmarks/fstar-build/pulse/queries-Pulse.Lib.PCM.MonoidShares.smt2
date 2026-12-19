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
(declare-fun FStar.Algebra.CommMonoid.CM (Universe Term Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.CM_@0 (Term) Universe)
; Projector
(declare-fun FStar.Algebra.CommMonoid.CM_@a (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.CM_@associativity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.CM_@commutativity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.CM_@identity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.CM_@mult (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.CM_@unit (Term) Term)
; Uninterpreted function symbol for impure function
(declare-fun FStar.Algebra.CommMonoid.__proj__CM__item__associativity (Universe Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Algebra.CommMonoid.__proj__CM__item__associativity@tok (Universe) Term)
; Uninterpreted function symbol for impure function
(declare-fun FStar.Algebra.CommMonoid.__proj__CM__item__commutativity (Universe Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Algebra.CommMonoid.__proj__CM__item__commutativity@tok (Universe) Term)
(declare-fun FStar.Algebra.CommMonoid.__proj__CM__item__mult (Universe Term Term) Term)
(declare-fun FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok (Universe) Term)
(declare-fun FStar.Algebra.CommMonoid.__proj__CM__item__unit (Universe Term Term) Term)
; Constructor
(declare-fun FStar.Algebra.CommMonoid.cm (Universe Term) Term)
; token
(declare-fun FStar.Algebra.CommMonoid.cm@tok (Universe) Term)
; Constructor
(declare-fun FStar.PCM.Mkpcm_ (Universe Term Term Term Term) Term)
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
; Constructor
(declare-fun FStar.PCM.pcm_ (Universe Term) Term)
; token
(declare-fun FStar.PCM.pcm_@tok (Universe) Term)
(declare-fun FStar.PCM.symrel (Universe Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
; x: a -> y: a -> z: a -> FStar.Pervasives.Lemma (ensures mult (mult x y) z == mult x (mult y z))
(declare-fun Tm_arrow_4b7637988285e4cbb50328f96f18a508 (Term Universe Term) Term)
; x: a -> y: a -> z: a{p.composable y z /\ p.composable x (p.op y z)}   -> FStar.Pervasives.Lemma     (ensures p.composable x y /\ p.composable (p.op x y) z /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d (Term Universe Term) Term)
; x: a -> FStar.Pervasives.Lemma (ensures mult unit x == x)
(declare-fun Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033 (Term Universe Term Term) Term)
; projectee: pcm' a -> x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_b3fac581c29dc335883c32c911e60a35 (Universe) Term)
; x: a -> y: a -> FStar.Pervasives.Lemma (ensures mult x y == mult y x)
(declare-fun Tm_arrow_c20a94fb2760b092732ae92fea745def (Term Universe Term) Term)
; projectee: pcm' a -> symrel a
(declare-fun Tm_arrow_c71e8e57f344346f459228466fb8d275 (Universe) Term)
; _: a -> _: a -> a
(declare-fun Tm_arrow_d64d4275ed8e577d65d5c1671754751b (Term Universe) Term)
; x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_da5936f5874c2d80cb185c7556127efb (Term Universe Term) Term)
; x: a -> y: a{p.composable x y} -> FStar.Pervasives.Lemma (ensures p.op x y == p.op y x)
(declare-fun Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d (Term Universe Term) Term)
; x: a -> y: a -> z: a{p.composable x y /\ p.composable (p.op x y) z}   -> FStar.Pervasives.Lemma     (ensures p.composable y z /\ p.composable x (p.op y z) /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_e14da214a54226494910be7e049c0cf9 (Term Universe Term) Term)
; x: a -> y: a{composable x y} -> a
(declare-fun Tm_arrow_e1534e83cb62e69f328ebb02235e963c (Term Universe Term) Term)
; projectee: cm a -> _: a -> _: a -> a
(declare-fun Tm_arrow_e33a6a9514db6f75aaa390f8c4222966 (Universe) Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_008234c63858379db49cc5ea2545247b (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_0c9cc7066f159da9f2304f36bc009670 (Universe Term Term Term) Term)
(declare-fun Tm_refine_0f4d2fc391b386a484bd7ea17e292db4 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b8db5a672f5081a8d8af76d8f5919128 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_be4af639e032fcbb412191e58f56a5c8 (Universe Term Term Term) Term)
(declare-fun Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db (Universe Term) Term)
(declare-fun Tm_refine_d348069c97a05bf0255ba9f6faec1321 (Universe Term Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_e999f29571cb29862018b18f47c1eeaf (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca (Universe Term Term Term Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Algebra.CommMonoid.CM ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 119)
  (=
   __@x0
   (FStar.Algebra.CommMonoid.CM
    (FStar.Algebra.CommMonoid.CM_@0 __@x0)
    (FStar.Algebra.CommMonoid.CM_@a __@x0)
    (FStar.Algebra.CommMonoid.CM_@unit __@x0)
    (FStar.Algebra.CommMonoid.CM_@mult __@x0)
    (FStar.Algebra.CommMonoid.CM_@identity __@x0)
    (FStar.Algebra.CommMonoid.CM_@associativity __@x0)
    (FStar.Algebra.CommMonoid.CM_@commutativity __@x0)))))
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
; interpretation_Tm_arrow_4b7637988285e4cbb50328f96f18a508
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,9-26,74); use=FStar.Algebra.CommMonoid.fst(25,23-26,74)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4b7637988285e4cbb50328f96f18a508 @x1 @u2 @x3))
     (and
      ;; def=FStar.Algebra.CommMonoid.fst(20,9-26,74); use=FStar.Algebra.CommMonoid.fst(25,23-26,74)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x1) (HasType @x6 @x1))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Tm_refine_0f4d2fc391b386a484bd7ea17e292db4 @u2 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_4b7637988285e4cbb50328f96f18a508.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.fst(20,9-26,74); use=FStar.Algebra.CommMonoid.fst(25,23-26,74)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_4b7637988285e4cbb50328f96f18a508.2))
      ;; def=FStar.Algebra.CommMonoid.fst(20,9-26,74); use=FStar.Algebra.CommMonoid.fst(25,23-26,74)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_4b7637988285e4cbb50328f96f18a508.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4b7637988285e4cbb50328f96f18a508 @x1 @u2 @x3)))
    :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_4b7637988285e4cbb50328f96f18a508))
  :named FStar.Algebra.CommMonoid_interpretation_Tm_arrow_4b7637988285e4cbb50328f96f18a508))
; interpretation_Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,9-24,49); use=FStar.Algebra.CommMonoid.fst(24,18-24,49)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033 @x1 @u2 @x3 @x4))
     (and
      ;; def=FStar.Algebra.CommMonoid.fst(20,9-24,49); use=FStar.Algebra.CommMonoid.fst(24,18-24,49)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (Tm_refine_be4af639e032fcbb412191e58f56a5c8 @u2 @x3 @x4 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033 @x1 @u2 @x3 @x4)))
    :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033))
  :named FStar.Algebra.CommMonoid_interpretation_Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033))
; interpretation_Tm_arrow_c20a94fb2760b092732ae92fea745def
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,9-27,65); use=FStar.Algebra.CommMonoid.fst(27,21-27,65)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c20a94fb2760b092732ae92fea745def @x1 @u2 @x3))
     (and
      ;; def=FStar.Algebra.CommMonoid.fst(20,9-27,65); use=FStar.Algebra.CommMonoid.fst(27,21-27,65)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x1))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_d348069c97a05bf0255ba9f6faec1321 @u2 @x3 @x4 @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_c20a94fb2760b092732ae92fea745def.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.fst(20,9-27,65); use=FStar.Algebra.CommMonoid.fst(27,21-27,65)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_c20a94fb2760b092732ae92fea745def.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c20a94fb2760b092732ae92fea745def @x1 @u2 @x3)))
    :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_c20a94fb2760b092732ae92fea745def))
  :named FStar.Algebra.CommMonoid_interpretation_Tm_arrow_c20a94fb2760b092732ae92fea745def))
; interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,9-20,10); use=FStar.Algebra.CommMonoid.fst(23,10-23,21)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2))
     (and
      ;; def=FStar.Algebra.CommMonoid.fst(20,9-20,10); use=FStar.Algebra.CommMonoid.fst(23,10-23,21)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.fst(20,9-20,10); use=FStar.Algebra.CommMonoid.fst(23,10-23,21)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2)))
    :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named FStar.Algebra.CommMonoid_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
; interpretation_Tm_arrow_e33a6a9514db6f75aaa390f8c4222966
;;; Fact-ids: Name FStar.Algebra.CommMonoid.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,9-21,6); use=FStar.Algebra.CommMonoid.fst(20,9-21,6)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e33a6a9514db6f75aaa390f8c4222966 @u1))
     (and
      ;; def=FStar.Algebra.CommMonoid.fst(20,9-21,6); use=FStar.Algebra.CommMonoid.fst(20,9-21,6)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Algebra.CommMonoid.cm @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_e33a6a9514db6f75aaa390f8c4222966.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.fst(20,9-21,6); use=FStar.Algebra.CommMonoid.fst(20,9-21,6)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_e33a6a9514db6f75aaa390f8c4222966.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e33a6a9514db6f75aaa390f8c4222966 @u1)))
    :qid FStar.Algebra.CommMonoid_interpretation_Tm_arrow_e33a6a9514db6f75aaa390f8c4222966))
  :named FStar.Algebra.CommMonoid_interpretation_Tm_arrow_e33a6a9514db6f75aaa390f8c4222966))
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
; Assumption: FStar.Algebra.CommMonoid.cm__uu___haseq
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm__uu___haseq; Namespace FStar.Algebra.CommMonoid
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
         (! (implies
           (and
            (HasType @x2 @x1)
            (HasType @x3 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0))
            (HasType @x4 (Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033 @x1 @u0 @x3 @x2))
            (HasType @x5 (Tm_arrow_4b7637988285e4cbb50328f96f18a508 @x1 @u0 @x3))
            (HasType @x6 (Tm_arrow_c20a94fb2760b092732ae92fea745def @x1 @u0 @x3)))
           (and
            (Valid (Prims.hasEq @u0 @x1))
            (Valid (Prims.hasEq @u0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033 @x1 @u0 @x3 @x2)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_4b7637988285e4cbb50328f96f18a508 @x1 @u0 @x3)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_c20a94fb2760b092732ae92fea745def @x1 @u0 @x3)))))
          :qid assumption_FStar.Algebra.CommMonoid.cm__uu___haseq.2)))
       (Valid (Prims.hasEq @u0 (FStar.Algebra.CommMonoid.cm @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (FStar.Algebra.CommMonoid.cm @u0 @x1)))
      :qid assumption_FStar.Algebra.CommMonoid.cm__uu___haseq.1))
    :qid assumption_FStar.Algebra.CommMonoid.cm__uu___haseq))
  :named assumption_FStar.Algebra.CommMonoid.cm__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (= 119 (Term_constr_id (FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6)))
    :pattern ((FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.CM))
  :named constructor_distinct_FStar.Algebra.CommMonoid.CM))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,5-20,7); use=FStar.Algebra.CommMonoid.fst(20,5-20,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 101 (Term_constr_id (FStar.Algebra.CommMonoid.cm @u0 @x1)))
    :pattern ((FStar.Algebra.CommMonoid.cm @u0 @x1))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.cm))
  :named constructor_distinct_FStar.Algebra.CommMonoid.cm))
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
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 106 (Term_constr_id (FStar.PCM.pcm_ @u0 @x1)))
    :pattern ((FStar.PCM.pcm_ @u0 @x1))
    :qid constructor_distinct_FStar.PCM.pcm_))
  :named constructor_distinct_FStar.PCM.pcm_))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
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
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)
      (FStar.Algebra.CommMonoid.cm @u1 @x8))
     (and
      (HasTypeFuel @u0 @x8 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x8)
      (HasTypeFuel @u0 @x4 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x8 @u1))
      (HasTypeFuel @u0 @x5 (Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033 @x8 @u1 @x4 @x3))
      (HasTypeFuel @u0 @x6 (Tm_arrow_4b7637988285e4cbb50328f96f18a508 @x8 @u1 @x4))
      (HasTypeFuel @u0 @x7 (Tm_arrow_c20a94fb2760b092732ae92fea745def @x8 @u1 @x4))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)
       (FStar.Algebra.CommMonoid.cm @u1 @x8)))
    :qid data_elim_FStar.Algebra.CommMonoid.CM))
  :named data_elim_FStar.Algebra.CommMonoid.CM))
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
; data constructor typing intro
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x2)
      (HasTypeFuel @u0 @x4 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x2 @u1))
      (HasTypeFuel @u0 @x5 (Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033 @x2 @u1 @x4 @x3))
      (HasTypeFuel @u0 @x6 (Tm_arrow_4b7637988285e4cbb50328f96f18a508 @x2 @u1 @x4))
      (HasTypeFuel @u0 @x7 (Tm_arrow_c20a94fb2760b092732ae92fea745def @x2 @u1 @x4)))
     (HasTypeFuel
      @u0
      (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)
      (FStar.Algebra.CommMonoid.cm @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)
       (FStar.Algebra.CommMonoid.cm @u1 @x2)))
    :qid data_typing_intro_FStar.Algebra.CommMonoid.CM@tok))
  :named data_typing_intro_FStar.Algebra.CommMonoid.CM@tok))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Algebra.CommMonoid.cm@tok @u0)))
    :pattern ((FStar.Algebra.CommMonoid.cm@tok @u0))
    :qid fresh_token_FStar.Algebra.CommMonoid.cm@tok))
  :named fresh_token_FStar.Algebra.CommMonoid.cm@tok))
; fresh token
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe))
   (! (= 107 (Term_constr_id (FStar.PCM.pcm_@tok @u0)))
    :pattern ((FStar.PCM.pcm_@tok @u0))
    :qid fresh_token_FStar.PCM.pcm_@tok))
  :named fresh_token_FStar.PCM.pcm_@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,5-20,7); use=FStar.Algebra.CommMonoid.fst(20,5-20,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.cm @u2 @x3))
     (and
      (is-FStar.Algebra.CommMonoid.CM @x1)
      (= @u2 (FStar.Algebra.CommMonoid.CM_@0 @x1))
      (= @x3 (FStar.Algebra.CommMonoid.CM_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.cm @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Algebra.CommMonoid.cm))
  :named fuel_guarded_inversion_FStar.Algebra.CommMonoid.cm))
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
; function token typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(23,4-23,8); use=FStar.Algebra.CommMonoid.fst(23,4-23,8)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u0)
     (Tm_arrow_e33a6a9514db6f75aaa390f8c4222966 @u0))
    :pattern ((FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u0))
    :qid function_token_typing_FStar.Algebra.CommMonoid.__proj__CM__item__mult))
  :named function_token_typing_FStar.Algebra.CommMonoid.__proj__CM__item__mult))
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
; haseq for Tm_refine_0f4d2fc391b386a484bd7ea17e292db4
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(26,22-26,74); use=FStar.Algebra.CommMonoid.fst(26,22-26,74)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0f4d2fc391b386a484bd7ea17e292db4 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0f4d2fc391b386a484bd7ea17e292db4 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_0f4d2fc391b386a484bd7ea17e292db4))
  :named haseqTm_refine_0f4d2fc391b386a484bd7ea17e292db4))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; haseq for Tm_refine_be4af639e032fcbb412191e58f56a5c8
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(24,23-24,49); use=FStar.Algebra.CommMonoid.fst(24,23-24,49)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_be4af639e032fcbb412191e58f56a5c8 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_be4af639e032fcbb412191e58f56a5c8 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_be4af639e032fcbb412191e58f56a5c8))
  :named haseqTm_refine_be4af639e032fcbb412191e58f56a5c8))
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
; haseq for Tm_refine_d348069c97a05bf0255ba9f6faec1321
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(27,33-27,65); use=FStar.Algebra.CommMonoid.fst(27,33-27,65)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d348069c97a05bf0255ba9f6faec1321 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_d348069c97a05bf0255ba9f6faec1321 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_d348069c97a05bf0255ba9f6faec1321))
  :named haseqTm_refine_d348069c97a05bf0255ba9f6faec1321))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! (and
   ;; def=FStar.Algebra.CommMonoid.fst(20,5-20,7); use=FStar.Algebra.CommMonoid.fst(20,5-20,7)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Algebra.CommMonoid.cm@tok @u0))
     :pattern ((FStar.Algebra.CommMonoid.cm@tok @u0))
     :qid kinding_FStar.Algebra.CommMonoid.cm@tok))
   ;; def=FStar.Algebra.CommMonoid.fst(20,5-20,7); use=FStar.Algebra.CommMonoid.fst(20,5-20,7)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Algebra.CommMonoid.cm @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Algebra.CommMonoid.cm @u0 @x1))
     :qid kinding_FStar.Algebra.CommMonoid.cm@tok.1)))
  :named kinding_FStar.Algebra.CommMonoid.cm@tok))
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
; kinding_Tm_arrow_4b7637988285e4cbb50328f96f18a508
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,9-26,74); use=FStar.Algebra.CommMonoid.fst(25,23-26,74)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_4b7637988285e4cbb50328f96f18a508 @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_4b7637988285e4cbb50328f96f18a508 @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_4b7637988285e4cbb50328f96f18a508))
  :named kinding_Tm_arrow_4b7637988285e4cbb50328f96f18a508))
; kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
  :named kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
; kinding_Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,9-24,49); use=FStar.Algebra.CommMonoid.fst(24,18-24,49)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033 @x0 @u1 @x2 @x3) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033 @x0 @u1 @x2 @x3) (Tm_type @u1)))
    :qid kinding_Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033))
  :named kinding_Tm_arrow_5234fe27558e4ac5dc1a4ff3df5dd033))
; kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
  :named kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
; kinding_Tm_arrow_c20a94fb2760b092732ae92fea745def
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,9-27,65); use=FStar.Algebra.CommMonoid.fst(27,21-27,65)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_c20a94fb2760b092732ae92fea745def @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_c20a94fb2760b092732ae92fea745def @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_c20a94fb2760b092732ae92fea745def))
  :named kinding_Tm_arrow_c20a94fb2760b092732ae92fea745def))
; kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275))
  :named kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275))
; kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,9-20,10); use=FStar.Algebra.CommMonoid.fst(23,10-23,21)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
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
; kinding_Tm_arrow_e33a6a9514db6f75aaa390f8c4222966
;;; Fact-ids: Name FStar.Algebra.CommMonoid.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,9-21,6); use=FStar.Algebra.CommMonoid.fst(20,9-21,6)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_e33a6a9514db6f75aaa390f8c4222966 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_e33a6a9514db6f75aaa390f8c4222966 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_e33a6a9514db6f75aaa390f8c4222966))
  :named kinding_Tm_arrow_e33a6a9514db6f75aaa390f8c4222966))
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,12-24,44); use=FStar.PCM.fst(24,30-24,44)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; Projector equation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(23,4-23,8); use=FStar.Algebra.CommMonoid.fst(23,4-23,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.__proj__CM__item__mult @u0 @x1 @x2)
     (FStar.Algebra.CommMonoid.CM_@mult @x2))
    :pattern ((FStar.Algebra.CommMonoid.__proj__CM__item__mult @u0 @x1 @x2))
    :qid proj_equation_FStar.Algebra.CommMonoid.CM_@mult))
  :named proj_equation_FStar.Algebra.CommMonoid.CM_@mult))
; Projector equation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.__proj__CM__item__unit; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(22,4-22,8); use=FStar.Algebra.CommMonoid.fst(22,4-22,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.__proj__CM__item__unit @u0 @x1 @x2)
     (FStar.Algebra.CommMonoid.CM_@unit @x2))
    :pattern ((FStar.Algebra.CommMonoid.__proj__CM__item__unit @u0 @x1 @x2))
    :qid proj_equation_FStar.Algebra.CommMonoid.CM_@unit))
  :named proj_equation_FStar.Algebra.CommMonoid.CM_@unit))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.CommMonoid.CM_@0 (FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     @u0)
    :pattern ((FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Algebra.CommMonoid.CM_@0))
  :named projection_inverse_FStar.Algebra.CommMonoid.CM_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.CommMonoid.CM_@a (FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     @x1)
    :pattern ((FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Algebra.CommMonoid.CM_@a))
  :named projection_inverse_FStar.Algebra.CommMonoid.CM_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.CommMonoid.CM_@associativity
      (FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     @x5)
    :pattern ((FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Algebra.CommMonoid.CM_@associativity))
  :named projection_inverse_FStar.Algebra.CommMonoid.CM_@associativity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.CommMonoid.CM_@commutativity
      (FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     @x6)
    :pattern ((FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Algebra.CommMonoid.CM_@commutativity))
  :named projection_inverse_FStar.Algebra.CommMonoid.CM_@commutativity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.CommMonoid.CM_@identity
      (FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     @x4)
    :pattern ((FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Algebra.CommMonoid.CM_@identity))
  :named projection_inverse_FStar.Algebra.CommMonoid.CM_@identity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.CommMonoid.CM_@mult (FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     @x3)
    :pattern ((FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Algebra.CommMonoid.CM_@mult))
  :named projection_inverse_FStar.Algebra.CommMonoid.CM_@mult))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Algebra.CommMonoid.CM_@unit (FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
     @x2)
    :pattern ((FStar.Algebra.CommMonoid.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid projection_inverse_FStar.Algebra.CommMonoid.CM_@unit))
  :named projection_inverse_FStar.Algebra.CommMonoid.CM_@unit))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(26,22-26,74); use=FStar.Algebra.CommMonoid.fst(26,22-26,74)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0f4d2fc391b386a484bd7ea17e292db4 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.fst(26,22-26,74)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.fst(26,22-26,27)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.fst(26,28-26,74); use=FStar.Algebra.CommMonoid.fst(26,22-26,27)
           (=
            (ApplyTT (ApplyTT @x3 (ApplyTT (ApplyTT @x3 @x4) @x5)) @x6)
            (ApplyTT (ApplyTT @x3 @x4) (ApplyTT (ApplyTT @x3 @x5) @x6))))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.fst(26,22-26,74)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.fst(26,22-26,74)
           (= @x7 @x1)))
         :qid refinement_interpretation_Tm_refine_0f4d2fc391b386a484bd7ea17e292db4.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_0f4d2fc391b386a484bd7ea17e292db4 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_0f4d2fc391b386a484bd7ea17e292db4))
  :named refinement_interpretation_Tm_refine_0f4d2fc391b386a484bd7ea17e292db4))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(24,23-24,49); use=FStar.Algebra.CommMonoid.fst(24,23-24,49)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_be4af639e032fcbb412191e58f56a5c8 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.fst(24,23-24,49)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.fst(24,23-24,28)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.fst(24,29-24,49); use=FStar.Algebra.CommMonoid.fst(24,23-24,28)
           (= (ApplyTT (ApplyTT @x3 @x4) @x5) @x5))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.fst(24,23-24,49)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.fst(24,23-24,49)
           (= @x6 @x1)))
         :qid refinement_interpretation_Tm_refine_be4af639e032fcbb412191e58f56a5c8.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_be4af639e032fcbb412191e58f56a5c8 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_be4af639e032fcbb412191e58f56a5c8))
  :named refinement_interpretation_Tm_refine_be4af639e032fcbb412191e58f56a5c8))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(27,33-27,65); use=FStar.Algebra.CommMonoid.fst(27,33-27,65)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d348069c97a05bf0255ba9f6faec1321 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.fst(27,33-27,65)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.fst(27,33-27,38)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.fst(27,39-27,65); use=FStar.Algebra.CommMonoid.fst(27,33-27,38)
           (= (ApplyTT (ApplyTT @x3 @x4) @x5) (ApplyTT (ApplyTT @x3 @x5) @x4)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.fst(27,33-27,65)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.fst(27,33-27,65)
           (= @x6 @x1)))
         :qid refinement_interpretation_Tm_refine_d348069c97a05bf0255ba9f6faec1321.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d348069c97a05bf0255ba9f6faec1321 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_d348069c97a05bf0255ba9f6faec1321))
  :named refinement_interpretation_Tm_refine_d348069c97a05bf0255ba9f6faec1321))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(26,22-26,74); use=FStar.Algebra.CommMonoid.fst(26,22-26,74)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_0f4d2fc391b386a484bd7ea17e292db4 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0f4d2fc391b386a484bd7ea17e292db4 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0f4d2fc391b386a484bd7ea17e292db4))
  :named refinement_kinding_Tm_refine_0f4d2fc391b386a484bd7ea17e292db4))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(24,23-24,49); use=FStar.Algebra.CommMonoid.fst(24,23-24,49)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_be4af639e032fcbb412191e58f56a5c8 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_be4af639e032fcbb412191e58f56a5c8 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_be4af639e032fcbb412191e58f56a5c8))
  :named refinement_kinding_Tm_refine_be4af639e032fcbb412191e58f56a5c8))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(27,33-27,65); use=FStar.Algebra.CommMonoid.fst(27,33-27,65)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_d348069c97a05bf0255ba9f6faec1321 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_d348069c97a05bf0255ba9f6faec1321 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d348069c97a05bf0255ba9f6faec1321))
  :named refinement_kinding_Tm_refine_d348069c97a05bf0255ba9f6faec1321))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.fst(21,4-21,6)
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
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)
      (FStar.Algebra.CommMonoid.cm @u1 @x8))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7)
       (FStar.Algebra.CommMonoid.cm @u1 @x8)))
    :qid subterm_ordering_FStar.Algebra.CommMonoid.CM))
  :named subterm_ordering_FStar.Algebra.CommMonoid.CM))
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
; Name-token correspondence
;;; Fact-ids: Name FStar.Algebra.CommMonoid.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(23,4-23,8); use=FStar.Algebra.CommMonoid.fst(23,4-23,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Algebra.CommMonoid.fst(23,4-23,8); use=FStar.Algebra.CommMonoid.fst(23,4-23,8)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u0) @x1) @x2)
       (FStar.Algebra.CommMonoid.__proj__CM__item__mult @u0 @x1 @x2))
      :pattern
       ((ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u0) @x1) @x2))
      :pattern ((FStar.Algebra.CommMonoid.__proj__CM__item__mult @u0 @x1 @x2))
      :qid token_correspondence_FStar.Algebra.CommMonoid.__proj__CM__item__mult.1))
    :pattern ((FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u0))
    :qid token_correspondence_FStar.Algebra.CommMonoid.__proj__CM__item__mult))
  :named token_correspondence_FStar.Algebra.CommMonoid.__proj__CM__item__mult))
; name-token correspondence
;;; Fact-ids: Name FStar.Algebra.CommMonoid.cm; Namespace FStar.Algebra.CommMonoid; Name FStar.Algebra.CommMonoid.CM; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(20,5-20,7); use=FStar.Algebra.CommMonoid.fst(20,5-20,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.Algebra.CommMonoid.cm@tok @u0) @x1) (FStar.Algebra.CommMonoid.cm @u0 @x1))
    :pattern ((ApplyTT (FStar.Algebra.CommMonoid.cm@tok @u0) @x1))
    :pattern ((FStar.Algebra.CommMonoid.cm @u0 @x1))
    :qid token_correspondence_FStar.Algebra.CommMonoid.cm@tok))
  :named token_correspondence_FStar.Algebra.CommMonoid.cm@tok))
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
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.PCM.pcm_@tok @u0) @x1) (FStar.PCM.pcm_ @u0 @x1))
    :pattern ((ApplyTT (FStar.PCM.pcm_@tok @u0) @x1))
    :pattern ((FStar.PCM.pcm_ @u0 @x1))
    :qid token_correspondence_FStar.PCM.pcm_@tok))
  :named token_correspondence_FStar.PCM.pcm_@tok))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(23,4-23,8); use=FStar.Algebra.CommMonoid.fst(23,4-23,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Algebra.CommMonoid.cm @u0 @x1)))
     (HasType
      (FStar.Algebra.CommMonoid.__proj__CM__item__mult @u0 @x1 @x2)
      (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
    :pattern ((FStar.Algebra.CommMonoid.__proj__CM__item__mult @u0 @x1 @x2))
    :qid typing_FStar.Algebra.CommMonoid.__proj__CM__item__mult))
  :named typing_FStar.Algebra.CommMonoid.__proj__CM__item__mult))
; free var typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.__proj__CM__item__unit; Namespace FStar.Algebra.CommMonoid
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(22,4-22,8); use=FStar.Algebra.CommMonoid.fst(22,4-22,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Algebra.CommMonoid.cm @u0 @x1)))
     (HasType (FStar.Algebra.CommMonoid.__proj__CM__item__unit @u0 @x1 @x2) @x1))
    :pattern ((FStar.Algebra.CommMonoid.__proj__CM__item__unit @u0 @x1 @x2))
    :qid typing_FStar.Algebra.CommMonoid.__proj__CM__item__unit))
  :named typing_FStar.Algebra.CommMonoid.__proj__CM__item__unit))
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
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,4-24,10); use=FStar.PCM.fst(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.symrel @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.PCM.symrel @u0 @x1))
    :qid typing_FStar.PCM.symrel))
  :named typing_FStar.PCM.symrel))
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
(declare-fun uu___316 () Universe)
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
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_dd394e898f49a83dbdacb14f1bad8f77))
  :named @kick_partial_app_dd394e898f49a83dbdacb14f1bad8f77))

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.__proj__CM__item__mult @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.__proj__CM__item__mult @u0 @x1 @x2))
    :qid @kick_partial_app_c470d57cc199aa67843a6a6522aba13f))
  :named @kick_partial_app_c470d57cc199aa67843a6a6522aba13f))

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_18d2148fb03f147faf9bdd5e37639f1d))
  :named @kick_partial_app_18d2148fb03f147faf9bdd5e37639f1d))








































; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.__proj__CM__item__associativity @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__associativity@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.__proj__CM__item__associativity @u0 @x1 @x2))
    :qid @kick_partial_app_519bf08a1b4dee94a6d3bd46a0b20de6))
  :named @kick_partial_app_519bf08a1b4dee94a6d3bd46a0b20de6))
(declare-fun Tm_abs_d5b6e31f6f20f61724b87354ba36c040 (Term Universe Term Term) Term)
; tot_fun_Tm_abs_d5b6e31f6f20f61724b87354ba36c040
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (and
     (IsTotFun (Tm_abs_d5b6e31f6f20f61724b87354ba36c040 @x0 @u1 @x2 @x3))
     ;; def=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
     (forall ((@x4 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_d5b6e31f6f20f61724b87354ba36c040 @x0 @u1 @x2 @x3) @x4))
       :pattern ((ApplyTT (Tm_abs_d5b6e31f6f20f61724b87354ba36c040 @x0 @u1 @x2 @x3) @x4))
       :qid tot_fun_Tm_abs_d5b6e31f6f20f61724b87354ba36c040.1)))
    :pattern ((Tm_abs_d5b6e31f6f20f61724b87354ba36c040 @x0 @u1 @x2 @x3))
    :qid tot_fun_Tm_abs_d5b6e31f6f20f61724b87354ba36c040))
  :named tot_fun_Tm_abs_d5b6e31f6f20f61724b87354ba36c040))
; interpretation_Tm_abs_d5b6e31f6f20f61724b87354ba36c040
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_d5b6e31f6f20f61724b87354ba36c040 @x3 @u4 @x5 @x6) @x0) @x1)
      @x2)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__associativity@tok @u4) @x3)
         @x6)
        @x0)
       @x1)
      @x2))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_d5b6e31f6f20f61724b87354ba36c040 @x3 @u4 @x5 @x6) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_d5b6e31f6f20f61724b87354ba36c040))
  :named interpretation_Tm_abs_d5b6e31f6f20f61724b87354ba36c040))





(declare-fun Tm_abs_61d03251c9fa934a62eb238e30862a64 (Term Universe Term Term) Term)
; tot_fun_Tm_abs_61d03251c9fa934a62eb238e30862a64
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (and
     (IsTotFun (Tm_abs_61d03251c9fa934a62eb238e30862a64 @x0 @u1 @x2 @x3))
     ;; def=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
     (forall ((@x4 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_61d03251c9fa934a62eb238e30862a64 @x0 @u1 @x2 @x3) @x4))
       :pattern ((ApplyTT (Tm_abs_61d03251c9fa934a62eb238e30862a64 @x0 @u1 @x2 @x3) @x4))
       :qid tot_fun_Tm_abs_61d03251c9fa934a62eb238e30862a64.1)))
    :pattern ((Tm_abs_61d03251c9fa934a62eb238e30862a64 @x0 @u1 @x2 @x3))
    :qid tot_fun_Tm_abs_61d03251c9fa934a62eb238e30862a64))
  :named tot_fun_Tm_abs_61d03251c9fa934a62eb238e30862a64))
; interpretation_Tm_abs_61d03251c9fa934a62eb238e30862a64
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_61d03251c9fa934a62eb238e30862a64 @x3 @u4 @x5 @x6) @x0) @x1)
      @x2)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__associativity@tok @u4) @x3)
         @x6)
        @x0)
       @x1)
      @x2))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_61d03251c9fa934a62eb238e30862a64 @x3 @u4 @x5 @x6) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_61d03251c9fa934a62eb238e30862a64))
  :named interpretation_Tm_abs_61d03251c9fa934a62eb238e30862a64))


; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.__proj__CM__item__commutativity @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__commutativity@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.__proj__CM__item__commutativity @u0 @x1 @x2))
    :qid @kick_partial_app_33a27beab8f28c953c1752bb4f50d20f))
  :named @kick_partial_app_33a27beab8f28c953c1752bb4f50d20f))
(declare-fun Tm_abs_addd68dfd72cdb88a2c5ce168754f079 (Term Universe Term Term) Term)
; tot_fun_Tm_abs_addd68dfd72cdb88a2c5ce168754f079
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(15,23-15,42); use=Pulse.Lib.PCM.MonoidShares.fst(15,23-15,42)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (IsTotFun (Tm_abs_addd68dfd72cdb88a2c5ce168754f079 @x0 @u1 @x2 @x3))
    :pattern ((Tm_abs_addd68dfd72cdb88a2c5ce168754f079 @x0 @u1 @x2 @x3))
    :qid tot_fun_Tm_abs_addd68dfd72cdb88a2c5ce168754f079))
  :named tot_fun_Tm_abs_addd68dfd72cdb88a2c5ce168754f079))
; interpretation_Tm_abs_addd68dfd72cdb88a2c5ce168754f079
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(15,23-15,42); use=Pulse.Lib.PCM.MonoidShares.fst(15,23-15,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_addd68dfd72cdb88a2c5ce168754f079 @x2 @u3 @x4 @x5) @x0) @x1)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__commutativity@tok @u3) @x2) @x5)
       @x0)
      @x1))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_addd68dfd72cdb88a2c5ce168754f079 @x2 @u3 @x4 @x5) @x0) @x1))
    :qid interpretation_Tm_abs_addd68dfd72cdb88a2c5ce168754f079))
  :named interpretation_Tm_abs_addd68dfd72cdb88a2c5ce168754f079))

(declare-fun Tm_abs_a3c18b5863130620edc6443d9d19b500 (Term Universe) Term)
; typing_Tm_abs_a3c18b5863130620edc6443d9d19b500
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(9,31-9,35); use=Pulse.Lib.PCM.MonoidShares.fst(9,31-9,35)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_abs_a3c18b5863130620edc6443d9d19b500 @x0 @u1)
     (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1))
    :pattern ((Tm_abs_a3c18b5863130620edc6443d9d19b500 @x0 @u1))
    :qid typing_Tm_abs_a3c18b5863130620edc6443d9d19b500))
  :named typing_Tm_abs_a3c18b5863130620edc6443d9d19b500))
; interpretation_Tm_abs_a3c18b5863130620edc6443d9d19b500
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(9,31-9,35); use=Pulse.Lib.PCM.MonoidShares.fst(9,31-9,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (= (ApplyTT (ApplyTT (Tm_abs_a3c18b5863130620edc6443d9d19b500 @x2 @u3) @x0) @x1) Prims.l_True)
    :pattern ((ApplyTT (ApplyTT (Tm_abs_a3c18b5863130620edc6443d9d19b500 @x2 @u3) @x0) @x1))
    :qid interpretation_Tm_abs_a3c18b5863130620edc6443d9d19b500))
  :named interpretation_Tm_abs_a3c18b5863130620edc6443d9d19b500))
; Encoding query formula : forall (a: Type) (m: FStar.Algebra.CommMonoid.cm a) (v: a).
;   (* - Could not prove post-condition *)
;   forall (b: FStar.PCM.pcm' a).
;     FStar.PCM.Mkpcm' (fun _ _ -> Prims.l_True) m.mult m.unit == b ==>
;     (forall (x: a) (y: a{b.composable x y}).
;         (* - Could not prove post-condition *)
;         forall (p: Prims.pure_post Prims.unit).
;           (forall (pure_result: Prims.unit). b.op x y == b.op y x ==> p pure_result) ==>
;           (forall (pure_result: Prims.unit). m.mult x y == m.mult y x ==> p pure_result)) /\
;     (forall (any_result: FStar.PCM.lem_commutative b).
;         (fun x y -> m.commutativity x y) == any_result ==>
;         (forall (x: a) (y: a) (z: a{b.composable y z /\ b.composable x (b.op y z)}).
;             (* - Could not prove post-condition *)
;             forall (p: Prims.pure_post Prims.unit).
;               (forall (pure_result: Prims.unit).
;                   b.composable x y /\ b.composable (b.op x y) z /\
;                   b.op x (b.op y z) == b.op (b.op x y) z ==>
;                   p pure_result) ==>
;               (forall (pure_result: Prims.unit).
;                   m.mult (m.mult x y) z == m.mult x (m.mult y z) ==> p pure_result)) /\
;         (forall (any_result: FStar.PCM.lem_assoc_l b).
;             (fun x y z -> m.associativity x y z) == any_result ==>
;             (forall (x: a) (y: a) (z: a{b.composable x y /\ b.composable (b.op x y) z}).
;                 (* - Could not prove post-condition *)
;                 forall (p: Prims.pure_post Prims.unit).
;                   (forall (pure_result: Prims.unit).
;                       b.composable y z /\ b.composable x (b.op y z) /\
;                       b.op x (b.op y z) == b.op (b.op x y) z ==>
;                       p pure_result) ==>
;                   (forall (pure_result: Prims.unit).
;                       m.mult (m.mult x y) z == m.mult x (m.mult y z) ==> p pure_result)) /\
;             (forall (any_result: FStar.PCM.lem_assoc_r b).
;                 (fun x y z -> m.associativity x y z) == any_result ==>
;                 (forall (x: a).
;                     (* - Could not prove post-condition *)
;                     forall (p: Prims.pure_post Prims.unit).
;                       (forall (pure_result: Prims.unit).
;                           b.composable x b.one /\ b.op x b.one == x ==> p pure_result) ==>
;                       (forall (pure_result: Prims.unit).
;                           m.mult x m.unit == m.mult m.unit x ==>
;                           (forall (pure_result: Prims.unit). m.mult m.unit x == x ==> p pure_result)
;                       )))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pcm_of’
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
       (HasType @x0 (Tm_type uu___316))
       (HasType @x1 (FStar.Algebra.CommMonoid.cm uu___316 @x0))
       (HasType @x2 @x0))
      ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.PCM.pcm_ uu___316 @x0))
          ;; def=Pulse.Lib.PCM.MonoidShares.fst(8,6-11,18); use=Pulse.Lib.PCM.MonoidShares.fst(8,6-11,18)
          (=
           (FStar.PCM.Mkpcm_
            uu___316
            @x0
            (Tm_abs_a3c18b5863130620edc6443d9d19b500 @x0 uu___316)
            (FStar.Algebra.CommMonoid.__proj__CM__item__mult uu___316 @x0 @x1)
            (FStar.Algebra.CommMonoid.__proj__CM__item__unit uu___316 @x0 @x1))
           @x3))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3)
         (and
          ;; def=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3); use=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3)
          (forall ((@x4 Term) (@x5 Term))
           (! (implies
             (and
              (HasType @x4 @x0)
              (HasType @x5 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 uu___316 @x0 @x3 @x4)))
             ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 (Prims.pure_post U_zero Prims.unit))
                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.MonoidShares.fst(15,23-15,42)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (or label_1 (HasType @x7 Prims.unit))
                     ;; def=FStar.PCM.fst(38,10-38,32); use=Pulse.Lib.PCM.MonoidShares.fst(15,23-15,42)
                     (or
                      label_2
                      ;; def=FStar.PCM.fst(38,10-38,32); use=Pulse.Lib.PCM.MonoidShares.fst(15,23-15,42)
                      (=
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok uu___316) @x0)
                          @x3)
                         @x4)
                        @x5)
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok uu___316) @x0)
                          @x3)
                         @x5)
                        @x4))))
                    ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(15,23-15,42)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(15,23-15,42)
                     (ApplyTT @x6 @x7)))
                   :pattern
                    (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(15,23-15,42)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(15,23-15,42)
                      (ApplyTT @x6 @x7)))
                   :qid @query.4)))
                ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.MonoidShares.fst(15,23-15,42)
                (forall ((@x7 Term))
                 (! (implies
                   (and
                    (HasType @x7 Prims.unit)
                    ;; def=FStar.Algebra.CommMonoid.fst(27,39-27,65); use=Pulse.Lib.PCM.MonoidShares.fst(15,25-15,38)
                    (=
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___316) @x0)
                        @x1)
                       @x4)
                      @x5)
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___316) @x0)
                        @x1)
                       @x5)
                      @x4)))
                   ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(15,23-15,42)
                   (Valid
                    ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(15,23-15,42)
                    (ApplyTT @x6 @x7)))
                  :qid @query.5)))
               :qid @query.3)))
            :qid @query.2))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (FStar.PCM.lem_commutative uu___316 @x0 @x3))
              ;; def=FStar.PCM.fst(71,2-71,6); use=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3)
              (= (Tm_abs_addd68dfd72cdb88a2c5ce168754f079 @x0 uu___316 @x3 @x1) @x4))
             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3)
             (and
              ;; def=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3); use=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3)
              (forall ((@x5 Term) (@x6 Term) (@x7 Term))
               (! (implies
                 (and
                  (HasType @x5 @x0)
                  (HasType @x6 @x0)
                  (HasType @x7 (Tm_refine_e999f29571cb29862018b18f47c1eeaf uu___316 @x0 @x3 @x6 @x5)))
                 ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3)
                 (forall ((@x8 Term))
                  (! (implies
                    (and
                     (HasType @x8 (Prims.pure_post U_zero Prims.unit))
                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
                     (forall ((@x9 Term))
                      (! (implies
                        (and
                         (or label_3 (HasType @x9 Prims.unit))
                         ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
                         (or
                          label_4
                          ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
                          (Valid
                           ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___316) @x0)
                              @x3)
                             @x5)
                            @x6)))
                         ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
                         (or
                          label_5
                          ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
                          (Valid
                           ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___316) @x0)
                              @x3)
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok uu___316) @x0)
                                @x3)
                               @x5)
                              @x6))
                            @x7)))
                         ;; def=FStar.PCM.fst(47,9-47,47); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
                         (or
                          label_6
                          ;; def=FStar.PCM.fst(47,9-47,47); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
                          (=
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok uu___316) @x0)
                              @x3)
                             @x5)
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok uu___316) @x0)
                               @x3)
                              @x6)
                             @x7))
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok uu___316) @x0)
                              @x3)
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok uu___316) @x0)
                                @x3)
                               @x5)
                              @x6))
                            @x7))))
                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
                         (ApplyTT @x8 @x9)))
                       :pattern
                        (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
                         (Valid
                          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
                          (ApplyTT @x8 @x9)))
                       :qid @query.9)))
                    ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
                    (forall ((@x9 Term))
                     (! (implies
                       (and
                        (HasType @x9 Prims.unit)
                        ;; def=FStar.Algebra.CommMonoid.fst(26,28-26,74); use=Pulse.Lib.PCM.MonoidShares.fst(16,28-16,41)
                        (=
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___316)
                             @x0)
                            @x1)
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___316)
                               @x0)
                              @x1)
                             @x5)
                            @x6))
                          @x7)
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___316)
                             @x0)
                            @x1)
                           @x5)
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___316)
                              @x0)
                             @x1)
                            @x6)
                           @x7))))
                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
                        (ApplyTT @x8 @x9)))
                      :qid @query.10)))
                   :qid @query.8)))
                :qid @query.7))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 (FStar.PCM.lem_assoc_l uu___316 @x0 @x3))
                  ;; def=FStar.PCM.fst(72,2-72,7); use=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3)
                  (= (Tm_abs_61d03251c9fa934a62eb238e30862a64 @x0 uu___316 @x3 @x1) @x5))
                 ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3)
                 (and
                  ;; def=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3); use=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3)
                  (forall ((@x6 Term) (@x7 Term) (@x8 Term))
                   (! (implies
                     (and
                      (HasType @x6 @x0)
                      (HasType @x7 @x0)
                      (HasType
                       @x8
                       (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 uu___316 @x0 @x3 @x6 @x7)))
                     ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3)
                     (forall ((@x9 Term))
                      (! (implies
                        (and
                         (HasType @x9 (Prims.pure_post U_zero Prims.unit))
                         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
                         (forall ((@x10 Term))
                          (! (implies
                            (and
                             (or label_7 (HasType @x10 Prims.unit))
                             ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
                             (or
                              label_8
                              ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
                              (Valid
                               ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___316)
                                   @x0)
                                  @x3)
                                 @x7)
                                @x8)))
                             ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
                             (or
                              label_9
                              ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
                              (Valid
                               ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___316)
                                   @x0)
                                  @x3)
                                 @x6)
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok uu___316) @x0)
                                   @x3)
                                  @x7)
                                 @x8))))
                             ;; def=FStar.PCM.fst(59,7-59,45); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
                             (or
                              label_10
                              ;; def=FStar.PCM.fst(59,7-59,45); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
                              (=
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok uu___316) @x0)
                                  @x3)
                                 @x6)
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok uu___316) @x0)
                                   @x3)
                                  @x7)
                                 @x8))
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok uu___316) @x0)
                                  @x3)
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok uu___316) @x0)
                                    @x3)
                                   @x6)
                                  @x7))
                                @x8))))
                            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
                            (Valid
                             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
                             (ApplyTT @x9 @x10)))
                           :pattern
                            (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
                             (Valid
                              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
                              (ApplyTT @x9 @x10)))
                           :qid @query.14)))
                        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType @x10 Prims.unit)
                            ;; def=FStar.Algebra.CommMonoid.fst(26,28-26,74); use=Pulse.Lib.PCM.MonoidShares.fst(17,30-17,43)
                            (=
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___316)
                                 @x0)
                                @x1)
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___316)
                                   @x0)
                                  @x1)
                                 @x6)
                                @x7))
                              @x8)
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___316)
                                 @x0)
                                @x1)
                               @x6)
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___316)
                                  @x0)
                                 @x1)
                                @x7)
                               @x8))))
                           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
                           (Valid
                            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
                            (ApplyTT @x9 @x10)))
                          :qid @query.15)))
                       :qid @query.13)))
                    :qid @query.12))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 (FStar.PCM.lem_assoc_r uu___316 @x0 @x3))
                      ;; def=FStar.PCM.fst(73,2-73,9); use=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3)
                      (= (Tm_abs_d5b6e31f6f20f61724b87354ba36c040 @x0 uu___316 @x3 @x1) @x6))
                     ;; def=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3); use=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3)
                     (forall ((@x7 Term))
                      (! (implies
                        (HasType @x7 @x0)
                        ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.MonoidShares.fst(8,1-20,3)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 (Prims.pure_post U_zero Prims.unit))
                            ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.MonoidShares.fst(18,24-18,62)
                            (forall ((@x9 Term))
                             (! (implies
                               (and
                                (or label_11 (HasType @x9 Prims.unit))
                                ;; def=FStar.PCM.fst(64,9-64,29); use=Pulse.Lib.PCM.MonoidShares.fst(18,24-18,62)
                                (or
                                 label_12
                                 ;; def=FStar.PCM.fst(64,9-64,29); use=Pulse.Lib.PCM.MonoidShares.fst(18,24-18,62)
                                 (Valid
                                  ;; def=FStar.PCM.fst(64,9-64,29); use=Pulse.Lib.PCM.MonoidShares.fst(18,24-18,62)
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___316)
                                      @x0)
                                     @x3)
                                    @x7)
                                   (FStar.PCM.__proj__Mkpcm___item__one uu___316 @x0 @x3))))
                                ;; def=FStar.PCM.fst(65,9-65,26); use=Pulse.Lib.PCM.MonoidShares.fst(18,24-18,62)
                                (or
                                 label_13
                                 ;; def=FStar.PCM.fst(65,9-65,26); use=Pulse.Lib.PCM.MonoidShares.fst(18,24-18,62)
                                 (=
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok uu___316) @x0)
                                     @x3)
                                    @x7)
                                   (FStar.PCM.__proj__Mkpcm___item__one uu___316 @x0 @x3))
                                  @x7)))
                               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(18,24-18,62)
                               (Valid
                                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(18,24-18,62)
                                (ApplyTT @x8 @x9)))
                              :pattern
                               (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(18,24-18,62)
                                (Valid
                                 ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(18,24-18,62)
                                 (ApplyTT @x8 @x9)))
                              :qid @query.19)))
                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.MonoidShares.fst(18,26-18,39)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 Prims.unit)
                               ;; def=FStar.Algebra.CommMonoid.fst(27,39-27,65); use=Pulse.Lib.PCM.MonoidShares.fst(18,26-18,39)
                               (=
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___316)
                                    @x0)
                                   @x1)
                                  @x7)
                                 (FStar.Algebra.CommMonoid.__proj__CM__item__unit uu___316 @x0 @x1))
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___316)
                                    @x0)
                                   @x1)
                                  (FStar.Algebra.CommMonoid.__proj__CM__item__unit uu___316 @x0 @x1))
                                 @x7)))
                              ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.MonoidShares.fst(18,52-18,60)
                              (forall ((@x10 Term))
                               (! (implies
                                 (and
                                  (HasType @x10 Prims.unit)
                                  ;; def=FStar.Algebra.CommMonoid.fst(24,29-24,49); use=Pulse.Lib.PCM.MonoidShares.fst(18,52-18,60)
                                  (=
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      (ApplyTT
                                       (FStar.Algebra.CommMonoid.__proj__CM__item__mult@tok uu___316)
                                       @x0)
                                      @x1)
                                     (FStar.Algebra.CommMonoid.__proj__CM__item__unit
                                      uu___316
                                      @x0
                                      @x1))
                                    @x7)
                                   @x7))
                                 ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(18,52-18,60)
                                 (Valid
                                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(18,52-18,60)
                                  (ApplyTT @x8 @x10)))
                                :qid @query.21)))
                             :qid @query.20)))
                          :qid @query.18)))
                       :qid @query.17)))
                    :qid @query.16))))
                :qid @query.11))))
            :qid @query.6))))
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

; QUERY ID: (Pulse.Lib.PCM.MonoidShares.pcm_of, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Addition@tok () Term)
; _: int -> _: int -> int
(declare-fun Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.CommMonoid.int_plus_cm; Namespace FStar.Algebra.CommMonoid
(assert
 (! (Valid (ApplyTT __uu__PartialApp Prims.op_Addition@tok))
  :named @kick_partial_app_e6040789326ec4b020bc6baa631c67f4))
; interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,13-508,34); use=Prims.fst(508,13-508,34)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623)
     (and
      ;; def=Prims.fst(508,13-508,34); use=Prims.fst(508,13-508,34)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.int) (HasType @x2 Prims.int))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.int))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623.1))
      (IsTotFun @x0)
      ;; def=Prims.fst(508,13-508,34); use=Prims.fst(508,13-508,34)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.int) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
    :qid Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
  :named Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Prims.op_Addition@tok Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
     ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
     (forall ((@x1 Term) (@x2 Term))
      (! (= (ApplyTT (ApplyTT Prims.op_Addition@tok @x1) @x2) (Prims.op_Addition @x1 @x2))
       :pattern ((Prims.op_Addition @x1 @x2))
       :qid function_token_typing_Prims.op_Addition.1)))
    :pattern ((ApplyTT @x0 Prims.op_Addition@tok))
    :qid function_token_typing_Prims.op_Addition))
  :named function_token_typing_Prims.op_Addition))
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
; kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! (HasType Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 (Tm_type U_zero))
  :named kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! (IsTotFun Prims.op_Addition@tok) :named primitive_tot_fun_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term))
   (! (IsTotFun (ApplyTT Prims.op_Addition@tok @x0))
    :pattern ((ApplyTT Prims.op_Addition@tok @x0))
    :qid primitive_tot_fun_Prims.op_Addition.1))
  :named primitive_tot_fun_Prims.op_Addition.1))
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
; Name-token correspondence
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT Prims.op_Addition@tok @x0) @x1) (Prims.op_Addition @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Prims.op_Addition@tok @x0) @x1))
    :qid token_correspondence_Prims.op_Addition))
  :named token_correspondence_Prims.op_Addition))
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
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: nat -> _: nat -> nat
(declare-fun Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba () Term)
; kinding_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba (Tm_type U_zero))
  :named kinding_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(23,8-23,11); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))
    :qid Pulse.Lib.PCM.MonoidShares_pre_typing_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))
  :named Pulse.Lib.PCM.MonoidShares_pre_typing_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))
; interpretation_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(23,8-23,11); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba)
     (and
      ;; def=Pulse.Lib.PCM.MonoidShares.fst(23,8-23,11); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.nat) (HasType @x2 Prims.nat))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.nat))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.PCM.MonoidShares_interpretation_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.PCM.MonoidShares.fst(23,8-23,11); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.PCM.MonoidShares_interpretation_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))
    :qid Pulse.Lib.PCM.MonoidShares_interpretation_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))
  :named Pulse.Lib.PCM.MonoidShares_interpretation_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))
(declare-fun Tm_refine_538b0d42494672356d39d7fbc2f78c75 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(24,23-24,49); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_538b0d42494672356d39d7fbc2f78c75 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_538b0d42494672356d39d7fbc2f78c75 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_538b0d42494672356d39d7fbc2f78c75))
  :named refinement_kinding_Tm_refine_538b0d42494672356d39d7fbc2f78c75))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(24,23-24,49); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_538b0d42494672356d39d7fbc2f78c75 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Prims.fst(422,7-422,10)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Prims.fst(422,7-422,10)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.fst(24,29-24,49); use=Prims.fst(422,7-422,10)
           (= (Prims.op_Addition (BoxInt 0) @x2) @x2))
          ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
           (= @x3 @x1)))
         :qid refinement_interpretation_Tm_refine_538b0d42494672356d39d7fbc2f78c75.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_538b0d42494672356d39d7fbc2f78c75 @x2)))
    :qid refinement_interpretation_Tm_refine_538b0d42494672356d39d7fbc2f78c75))
  :named refinement_interpretation_Tm_refine_538b0d42494672356d39d7fbc2f78c75))
; haseq for Tm_refine_538b0d42494672356d39d7fbc2f78c75
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(24,23-24,49); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_538b0d42494672356d39d7fbc2f78c75 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_538b0d42494672356d39d7fbc2f78c75 @x0))))
    :qid haseqTm_refine_538b0d42494672356d39d7fbc2f78c75))
  :named haseqTm_refine_538b0d42494672356d39d7fbc2f78c75))
; x: nat -> Lemma (ensures 0 + x == x)
(declare-fun Tm_arrow_835fcbb463c93aa965e38ed45281a007 () Term)
; kinding_Tm_arrow_835fcbb463c93aa965e38ed45281a007
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_835fcbb463c93aa965e38ed45281a007 (Tm_type U_zero))
  :named kinding_Tm_arrow_835fcbb463c93aa965e38ed45281a007))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(23,8-23,11); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_835fcbb463c93aa965e38ed45281a007)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_835fcbb463c93aa965e38ed45281a007))
    :qid Pulse.Lib.PCM.MonoidShares_pre_typing_Tm_arrow_835fcbb463c93aa965e38ed45281a007))
  :named Pulse.Lib.PCM.MonoidShares_pre_typing_Tm_arrow_835fcbb463c93aa965e38ed45281a007))
; interpretation_Tm_arrow_835fcbb463c93aa965e38ed45281a007
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(23,8-23,11); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_835fcbb463c93aa965e38ed45281a007)
     (and
      ;; def=Pulse.Lib.PCM.MonoidShares.fst(23,8-23,11); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Prims.nat)
         (HasType (ApplyTT @x0 @x1) (Tm_refine_538b0d42494672356d39d7fbc2f78c75 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.PCM.MonoidShares_interpretation_Tm_arrow_835fcbb463c93aa965e38ed45281a007.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_835fcbb463c93aa965e38ed45281a007))
    :qid Pulse.Lib.PCM.MonoidShares_interpretation_Tm_arrow_835fcbb463c93aa965e38ed45281a007))
  :named Pulse.Lib.PCM.MonoidShares_interpretation_Tm_arrow_835fcbb463c93aa965e38ed45281a007))
(declare-fun Tm_refine_a6f2cdba414705844dda5dcffbb83fd3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(26,22-26,74); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_a6f2cdba414705844dda5dcffbb83fd3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a6f2cdba414705844dda5dcffbb83fd3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a6f2cdba414705844dda5dcffbb83fd3))
  :named refinement_kinding_Tm_refine_a6f2cdba414705844dda5dcffbb83fd3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(26,22-26,74); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a6f2cdba414705844dda5dcffbb83fd3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Prims.fst(422,7-422,10)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Prims.fst(422,7-422,10)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.fst(26,28-26,74); use=Prims.fst(422,7-422,10)
           (=
            (Prims.op_Addition (Prims.op_Addition @x2 @x3) @x4)
            (Prims.op_Addition @x2 (Prims.op_Addition @x3 @x4))))
          ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Prims.fst(422,7-422,10)
           (= @x5 @x1)))
         :qid refinement_interpretation_Tm_refine_a6f2cdba414705844dda5dcffbb83fd3.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a6f2cdba414705844dda5dcffbb83fd3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_a6f2cdba414705844dda5dcffbb83fd3))
  :named refinement_interpretation_Tm_refine_a6f2cdba414705844dda5dcffbb83fd3))
; haseq for Tm_refine_a6f2cdba414705844dda5dcffbb83fd3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Algebra.CommMonoid.fst(26,22-26,74); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a6f2cdba414705844dda5dcffbb83fd3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a6f2cdba414705844dda5dcffbb83fd3 @x0 @x1 @x2))))
    :qid haseqTm_refine_a6f2cdba414705844dda5dcffbb83fd3))
  :named haseqTm_refine_a6f2cdba414705844dda5dcffbb83fd3))
; x: nat -> y: nat -> z: nat -> Lemma (ensures x + y + z == x + (y + z))
(declare-fun Tm_arrow_d41d760eb5b0f1ceb9917230c49f2db1 () Term)
; kinding_Tm_arrow_d41d760eb5b0f1ceb9917230c49f2db1
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_d41d760eb5b0f1ceb9917230c49f2db1 (Tm_type U_zero))
  :named kinding_Tm_arrow_d41d760eb5b0f1ceb9917230c49f2db1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(23,8-23,11); use=Prims.fst(422,7-422,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_d41d760eb5b0f1ceb9917230c49f2db1)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_d41d760eb5b0f1ceb9917230c49f2db1))
    :qid Pulse.Lib.PCM.MonoidShares_pre_typing_Tm_arrow_d41d760eb5b0f1ceb9917230c49f2db1))
  :named Pulse.Lib.PCM.MonoidShares_pre_typing_Tm_arrow_d41d760eb5b0f1ceb9917230c49f2db1))
; interpretation_Tm_arrow_d41d760eb5b0f1ceb9917230c49f2db1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(23,8-23,11); use=Prims.fst(422,7-422,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_d41d760eb5b0f1ceb9917230c49f2db1)
     (and
      ;; def=Pulse.Lib.PCM.MonoidShares.fst(23,8-23,11); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x1 Prims.nat) (HasType @x2 Prims.nat) (HasType @x3 Prims.nat))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)
          (Tm_refine_a6f2cdba414705844dda5dcffbb83fd3 @x1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid Pulse.Lib.PCM.MonoidShares_interpretation_Tm_arrow_d41d760eb5b0f1ceb9917230c49f2db1.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.PCM.MonoidShares.fst(23,8-23,11); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.PCM.MonoidShares_interpretation_Tm_arrow_d41d760eb5b0f1ceb9917230c49f2db1.2))
      ;; def=Pulse.Lib.PCM.MonoidShares.fst(23,8-23,11); use=Prims.fst(422,7-422,10)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.nat) (HasType @x2 Prims.nat))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.PCM.MonoidShares_interpretation_Tm_arrow_d41d760eb5b0f1ceb9917230c49f2db1.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_d41d760eb5b0f1ceb9917230c49f2db1))
    :qid Pulse.Lib.PCM.MonoidShares_interpretation_Tm_arrow_d41d760eb5b0f1ceb9917230c49f2db1))
  :named Pulse.Lib.PCM.MonoidShares_interpretation_Tm_arrow_d41d760eb5b0f1ceb9917230c49f2db1))

(declare-fun Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76 () Term)
; typing_Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76 Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba)
  :named typing_Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76))
; interpretation_Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(23,26-23,31); use=Pulse.Lib.PCM.MonoidShares.fst(23,26-23,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76 @x0) @x1)
     (Prims.op_Addition @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76 @x0) @x1))
    :qid interpretation_Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76))
  :named interpretation_Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76))
; Encoding query formula : (forall (x: Prims.nat) (y: Prims.nat). (* - Could not prove post-condition *) x + y >= 0) /\
; (forall (any_result: (_: Prims.nat -> _: Prims.nat -> Prims.nat)).
;     (fun x y -> x + y) == any_result ==>
;     (forall (x: Prims.nat).
;         (* - Could not prove post-condition *)
;         forall (p: Prims.pure_post Prims.unit).
;           (forall (pure_result: Prims.unit). 0 + x == x ==> p pure_result) ==>
;           (forall (any_result: Prims.unit). p any_result)) /\
;     (forall (any_result: (x: Prims.nat -> FStar.Pervasives.Lemma (ensures 0 + x == x))).
;         (forall (x: Prims.nat) (y: Prims.nat) (z: Prims.nat).
;             (* - Could not prove post-condition *)
;             forall (p: Prims.pure_post Prims.unit).
;               (forall (pure_result: Prims.unit). x + y + z == x + (y + z) ==> p pure_result) ==>
;               (forall (any_result: Prims.unit). p any_result)) /\
;         (forall (any_result:
;             (x: Prims.nat -> y: Prims.nat -> z: Prims.nat
;                 -> FStar.Pervasives.Lemma (ensures x + y + z == x + (y + z))))
;             (x: Prims.nat)
;             (y: Prims.nat).
;             (* - Could not prove post-condition *)
;             forall (p: Prims.pure_post Prims.unit).
;               (forall (pure_result: Prims.unit). x + y == y + x ==> p pure_result) ==>
;               (forall (any_result: Prims.unit). p any_result))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let nat_plus_cm’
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
   ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
   (and
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat))
       ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.PCM.MonoidShares.fst(23,26-23,31)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.PCM.MonoidShares.fst(23,26-23,31)
        (>= (BoxInt_proj_0 (Prims.op_Addition @x0 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
      :qid @query))
    ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba)
        ;; def=FStar.Algebra.CommMonoid.fst(23,4-23,8); use=FStar.Algebra.CommMonoid.fst(23,4-23,8)
        (= Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76 @x0))
       ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
       (and
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 Prims.nat)
           ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.pure_post U_zero Prims.unit))
               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.MonoidShares.fst(23,43-23,45)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (or label_2 (HasType @x3 Prims.unit))
                   ;; def=FStar.Algebra.CommMonoid.fst(24,29-24,49); use=Pulse.Lib.PCM.MonoidShares.fst(23,43-23,45)
                   (or
                    label_3
                    ;; def=FStar.Algebra.CommMonoid.fst(24,29-24,49); use=Pulse.Lib.PCM.MonoidShares.fst(23,43-23,45)
                    (= (Prims.op_Addition (BoxInt 0) @x1) @x1)))
                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(23,43-23,45)
                  (Valid
                   ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(23,43-23,45)
                   (ApplyTT @x2 @x3)))
                 :pattern
                  (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(23,43-23,45)
                   (Valid
                    ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(23,43-23,45)
                    (ApplyTT @x2 @x3)))
                 :qid @query.4)))
              ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 Prims.unit)
                 ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
                 (Valid
                  ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
                  (ApplyTT @x2 @x3)))
                :qid @query.5)))
             :qid @query.3)))
          :qid @query.2))
        ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 Tm_arrow_835fcbb463c93aa965e38ed45281a007)
           ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
           (and
            (forall ((@x2 Term) (@x3 Term) (@x4 Term))
             (! (implies
               (and (HasType @x2 Prims.nat) (HasType @x3 Prims.nat) (HasType @x4 Prims.nat))
               ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 (Prims.pure_post U_zero Prims.unit))
                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.MonoidShares.fst(23,61-23,63)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (or label_4 (HasType @x6 Prims.unit))
                       ;; def=FStar.Algebra.CommMonoid.fst(26,28-26,74); use=Pulse.Lib.PCM.MonoidShares.fst(23,61-23,63)
                       (or
                        label_5
                        ;; def=FStar.Algebra.CommMonoid.fst(26,28-26,74); use=Pulse.Lib.PCM.MonoidShares.fst(23,61-23,63)
                        (=
                         (Prims.op_Addition (Prims.op_Addition @x2 @x3) @x4)
                         (Prims.op_Addition @x2 (Prims.op_Addition @x3 @x4)))))
                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(23,61-23,63)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(23,61-23,63)
                       (ApplyTT @x5 @x6)))
                     :pattern
                      (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(23,61-23,63)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(23,61-23,63)
                        (ApplyTT @x5 @x6)))
                     :qid @query.9)))
                  ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                  (forall ((@x6 Term))
                   (! (implies
                     (HasType @x6 Prims.unit)
                     ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
                     (Valid
                      ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
                      (ApplyTT @x5 @x6)))
                    :qid @query.10)))
                 :qid @query.8)))
              :qid @query.7))
            ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Tm_arrow_d41d760eb5b0f1ceb9917230c49f2db1)
               (forall ((@x3 Term) (@x4 Term))
                (! (implies
                  (and (HasType @x3 Prims.nat) (HasType @x4 Prims.nat))
                  ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
                  (forall ((@x5 Term))
                   (! (implies
                     (and
                      (HasType @x5 (Prims.pure_post U_zero Prims.unit))
                      ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.MonoidShares.fst(23,77-23,79)
                      (forall ((@x6 Term))
                       (! (implies
                         (and
                          (or label_6 (HasType @x6 Prims.unit))
                          ;; def=FStar.Algebra.CommMonoid.fst(27,39-27,65); use=Pulse.Lib.PCM.MonoidShares.fst(23,77-23,79)
                          (or
                           label_7
                           ;; def=FStar.Algebra.CommMonoid.fst(27,39-27,65); use=Pulse.Lib.PCM.MonoidShares.fst(23,77-23,79)
                           (= (Prims.op_Addition @x3 @x4) (Prims.op_Addition @x4 @x3))))
                         ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(23,77-23,79)
                         (Valid
                          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(23,77-23,79)
                          (ApplyTT @x5 @x6)))
                        :pattern
                         (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(23,77-23,79)
                          (Valid
                           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.MonoidShares.fst(23,77-23,79)
                           (ApplyTT @x5 @x6)))
                        :qid @query.14)))
                     ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
                     (forall ((@x6 Term))
                      (! (implies
                        (HasType @x6 Prims.unit)
                        ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
                        (Valid
                         ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
                         (ApplyTT @x5 @x6)))
                       :qid @query.15)))
                    :qid @query.13)))
                 :qid @query.12)))
              :qid @query.11))))
          :qid @query.6))))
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

; QUERY ID: (Pulse.Lib.PCM.MonoidShares.nat_plus_cm, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Uninterpreted name for impure function
(declare-fun FStar.Algebra.CommMonoid.__proj__CM__item__identity@tok (Universe) Term)
; Constructor
(declare-fun FStar.PCM.Mkpcm (Universe Term Term Term Term Term Term Term) Term)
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
(declare-fun FStar.PCM.__proj__Mkpcm__item__p (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine@tok (Universe) Term)
(declare-fun FStar.PCM.compatible (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.composable (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.lem_is_unit (Universe Term Term) Term)
(declare-fun FStar.PCM.op (Universe Term Term Term Term) Term)
; Constructor
(declare-fun FStar.PCM.pcm (Universe Term) Term)
; token
(declare-fun FStar.PCM.pcm@tok (Universe) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Pulse.Lib.PCM.MonoidShares.nat_plus_cm (Dummy_sort) Term)
(declare-fun Pulse.Lib.PCM.MonoidShares.pcm_of (Universe Term Term Term) Term)
(declare-fun Pulse.Lib.PCM.MonoidShares.pcm_of_nat (Term) Term)
(declare-fun Tm_abs_2afc16e7c25800216d260b486a4845ed (Term Universe Term) Term)
(declare-fun Tm_abs_3d3fca0def3c3ff29f90191a5d89185e (Term Universe Term) Term)
(declare-fun Tm_abs_5a421bbb8ce55b9112f9c32d6a4285f6 () Term)
(declare-fun Tm_abs_739aab600d51cfe9cde739f9f13c2449 () Term)
(declare-fun Tm_abs_a3c18b5863130620edc6443d9d19b500 (Term Universe) Term)
(declare-fun Tm_abs_a48a2dc87f0c5f85ae5babd42f36ebd9 () Term)
(declare-fun Tm_abs_a554333e41fe09d0a618a331aa416c78 (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_ad57281ed191e5ad3eaa8c4e9cd38e13 (Term Universe Term) Term)
(declare-fun Tm_abs_ba24768928823bdb773772d355cf1c5d (Term Universe Term) Term)
(declare-fun Tm_abs_bbe35688f65597ca47397731b7dbee6c (Term Universe Term) Term)
(declare-fun Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76 () Term)
; x: nat -> y: nat -> nat
(declare-fun Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba () Term)
; projectee: pcm a -> _: a -> Prims.prop
(declare-fun Tm_arrow_332060865f066facd747a5d9fce4066e (Universe) Term)
; x: a -> FStar.Pervasives.Lemma (ensures p.composable x p.one /\ p.op x p.one == x)
(declare-fun Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e (Term Universe Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_b12092c65c1c48799fb8f0642b431935 (Universe Term Term Term) Term)
(declare-fun Tm_refine_e4bacacd37ffee86dbfec609a586dee4 (Universe Term Term Term) Term)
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
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.pcm_of; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_4eadc52bd357bb3a355473b5f101c639))
  :named @kick_partial_app_4eadc52bd357bb3a355473b5f101c639))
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
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.pcm_of; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_8554a603a50ff7cbad0da19505c89e8e))
  :named @kick_partial_app_8554a603a50ff7cbad0da19505c89e8e))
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
; interpretation_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.nat_plus_cm; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(23,8-23,11); use=Pulse.Lib.PCM.MonoidShares.fst(23,4-23,6)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba)
     (and
      ;; def=Pulse.Lib.PCM.MonoidShares.fst(23,8-23,11); use=Pulse.Lib.PCM.MonoidShares.fst(23,4-23,6)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.nat) (HasType @x2 Prims.nat))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.nat))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Pulse.Lib.PCM.MonoidShares_interpretation_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.PCM.MonoidShares.fst(23,8-23,11); use=Pulse.Lib.PCM.MonoidShares.fst(23,4-23,6)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.PCM.MonoidShares_interpretation_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))
    :qid Pulse.Lib.PCM.MonoidShares_interpretation_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))
  :named Pulse.Lib.PCM.MonoidShares_interpretation_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))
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
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 158 (Term_constr_id (FStar.PCM.pcm @u0 @x1)))
    :pattern ((FStar.PCM.pcm @u0 @x1))
    :qid constructor_distinct_FStar.PCM.pcm))
  :named constructor_distinct_FStar.PCM.pcm))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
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
; Equation for Pulse.Lib.PCM.MonoidShares.nat_plus_cm
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.nat_plus_cm; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(22,4-22,15); use=Pulse.Lib.PCM.MonoidShares.fst(22,4-22,15)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Lib.PCM.MonoidShares.fst(22,4-22,15); use=Pulse.Lib.PCM.MonoidShares.fst(22,4-22,15)
     (Pulse.Lib.PCM.MonoidShares.nat_plus_cm @u0)
     (FStar.Algebra.CommMonoid.CM
      U_zero
      Prims.nat
      (BoxInt 0)
      Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76
      Tm_abs_a48a2dc87f0c5f85ae5babd42f36ebd9
      Tm_abs_739aab600d51cfe9cde739f9f13c2449
      Tm_abs_5a421bbb8ce55b9112f9c32d6a4285f6))
    :pattern
     (;; def=Pulse.Lib.PCM.MonoidShares.fst(22,4-22,15); use=Pulse.Lib.PCM.MonoidShares.fst(22,4-22,15)
      (Pulse.Lib.PCM.MonoidShares.nat_plus_cm @u0))
    :qid equation_Pulse.Lib.PCM.MonoidShares.nat_plus_cm))
  :named equation_Pulse.Lib.PCM.MonoidShares.nat_plus_cm))
; Equation for Pulse.Lib.PCM.MonoidShares.pcm_of
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.pcm_of; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(6,4-6,10); use=Pulse.Lib.PCM.MonoidShares.fst(6,4-6,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.PCM.MonoidShares.pcm_of @u0 @x1 @x2 @x3)
     (FStar.PCM.Mkpcm
      @u0
      @x1
      (FStar.PCM.Mkpcm_
       @u0
       @x1
       (Tm_abs_a3c18b5863130620edc6443d9d19b500 @x1 @u0)
       (FStar.Algebra.CommMonoid.__proj__CM__item__mult @u0 @x1 @x2)
       (FStar.Algebra.CommMonoid.__proj__CM__item__unit @u0 @x1 @x2))
      (Tm_abs_ad57281ed191e5ad3eaa8c4e9cd38e13 @x1 @u0 @x2)
      (Tm_abs_3d3fca0def3c3ff29f90191a5d89185e @x1 @u0 @x2)
      (Tm_abs_bbe35688f65597ca47397731b7dbee6c @x1 @u0 @x2)
      (Tm_abs_2afc16e7c25800216d260b486a4845ed @x1 @u0 @x2)
      (Tm_abs_ba24768928823bdb773772d355cf1c5d @x1 @u0 @x3)))
    :pattern ((Pulse.Lib.PCM.MonoidShares.pcm_of @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.PCM.MonoidShares.pcm_of))
  :named equation_Pulse.Lib.PCM.MonoidShares.pcm_of))
; Equation for Pulse.Lib.PCM.MonoidShares.pcm_of_nat
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.pcm_of_nat; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(25,4-25,14); use=Pulse.Lib.PCM.MonoidShares.fst(25,4-25,14)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.PCM.MonoidShares.pcm_of_nat @x0)
     (Pulse.Lib.PCM.MonoidShares.pcm_of
      U_zero
      Prims.nat
      (Pulse.Lib.PCM.MonoidShares.nat_plus_cm Dummy_value)
      @x0))
    :pattern ((Pulse.Lib.PCM.MonoidShares.pcm_of_nat @x0))
    :qid equation_Pulse.Lib.PCM.MonoidShares.pcm_of_nat))
  :named equation_Pulse.Lib.PCM.MonoidShares.pcm_of_nat))
; fresh token
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe))
   (! (= 159 (Term_constr_id (FStar.PCM.pcm@tok @u0)))
    :pattern ((FStar.PCM.pcm@tok @u0))
    :qid fresh_token_FStar.PCM.pcm@tok))
  :named fresh_token_FStar.PCM.pcm@tok))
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
; interpretation_Tm_abs_2afc16e7c25800216d260b486a4845ed
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.pcm_of; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(18,24-18,62); use=Pulse.Lib.PCM.MonoidShares.fst(18,24-18,62)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_2afc16e7c25800216d260b486a4845ed @x1 @u2 @x3) @x0)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__identity@tok @u2) @x1) @x3)
      @x0))
    :pattern ((ApplyTT (Tm_abs_2afc16e7c25800216d260b486a4845ed @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_2afc16e7c25800216d260b486a4845ed))
  :named interpretation_Tm_abs_2afc16e7c25800216d260b486a4845ed))
; interpretation_Tm_abs_3d3fca0def3c3ff29f90191a5d89185e
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.pcm_of; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (Tm_abs_3d3fca0def3c3ff29f90191a5d89185e @x3 @u4 @x5) @x0) @x1) @x2)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__associativity@tok @u4) @x3)
         @x5)
        @x0)
       @x1)
      @x2))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (Tm_abs_3d3fca0def3c3ff29f90191a5d89185e @x3 @u4 @x5) @x0) @x1) @x2))
    :qid interpretation_Tm_abs_3d3fca0def3c3ff29f90191a5d89185e))
  :named interpretation_Tm_abs_3d3fca0def3c3ff29f90191a5d89185e))
; interpretation_Tm_abs_5a421bbb8ce55b9112f9c32d6a4285f6
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.nat_plus_cm; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(23,77-23,79); use=Pulse.Lib.PCM.MonoidShares.fst(23,77-23,79)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT Tm_abs_5a421bbb8ce55b9112f9c32d6a4285f6 @x0) @x1) Tm_unit)
    :pattern ((ApplyTT (ApplyTT Tm_abs_5a421bbb8ce55b9112f9c32d6a4285f6 @x0) @x1))
    :qid interpretation_Tm_abs_5a421bbb8ce55b9112f9c32d6a4285f6))
  :named interpretation_Tm_abs_5a421bbb8ce55b9112f9c32d6a4285f6))
; interpretation_Tm_abs_739aab600d51cfe9cde739f9f13c2449
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.nat_plus_cm; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(23,61-23,63); use=Pulse.Lib.PCM.MonoidShares.fst(23,61-23,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (ApplyTT (ApplyTT (ApplyTT Tm_abs_739aab600d51cfe9cde739f9f13c2449 @x0) @x1) @x2) Tm_unit)
    :pattern ((ApplyTT (ApplyTT (ApplyTT Tm_abs_739aab600d51cfe9cde739f9f13c2449 @x0) @x1) @x2))
    :qid interpretation_Tm_abs_739aab600d51cfe9cde739f9f13c2449))
  :named interpretation_Tm_abs_739aab600d51cfe9cde739f9f13c2449))
; interpretation_Tm_abs_a3c18b5863130620edc6443d9d19b500
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.pcm_of; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(9,31-9,35); use=Pulse.Lib.PCM.MonoidShares.fst(9,31-9,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (= (ApplyTT (ApplyTT (Tm_abs_a3c18b5863130620edc6443d9d19b500 @x2 @u3) @x0) @x1) Prims.l_True)
    :pattern ((ApplyTT (ApplyTT (Tm_abs_a3c18b5863130620edc6443d9d19b500 @x2 @u3) @x0) @x1))
    :qid interpretation_Tm_abs_a3c18b5863130620edc6443d9d19b500))
  :named interpretation_Tm_abs_a3c18b5863130620edc6443d9d19b500))
; interpretation_Tm_abs_a48a2dc87f0c5f85ae5babd42f36ebd9
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.nat_plus_cm; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(23,43-23,45); use=Pulse.Lib.PCM.MonoidShares.fst(23,43-23,45)
  (forall ((@x0 Term))
   (! (= (ApplyTT Tm_abs_a48a2dc87f0c5f85ae5babd42f36ebd9 @x0) Tm_unit)
    :pattern ((ApplyTT Tm_abs_a48a2dc87f0c5f85ae5babd42f36ebd9 @x0))
    :qid interpretation_Tm_abs_a48a2dc87f0c5f85ae5babd42f36ebd9))
  :named interpretation_Tm_abs_a48a2dc87f0c5f85ae5babd42f36ebd9))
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
; interpretation_Tm_abs_ad57281ed191e5ad3eaa8c4e9cd38e13
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.pcm_of; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(15,23-15,42); use=Pulse.Lib.PCM.MonoidShares.fst(15,23-15,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_ad57281ed191e5ad3eaa8c4e9cd38e13 @x2 @u3 @x4) @x0) @x1)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__commutativity@tok @u3) @x2) @x4)
       @x0)
      @x1))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_ad57281ed191e5ad3eaa8c4e9cd38e13 @x2 @u3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_ad57281ed191e5ad3eaa8c4e9cd38e13))
  :named interpretation_Tm_abs_ad57281ed191e5ad3eaa8c4e9cd38e13))
; interpretation_Tm_abs_ba24768928823bdb773772d355cf1c5d
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.pcm_of; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(19,23-19,29); use=Pulse.Lib.PCM.MonoidShares.fst(19,23-19,29)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_ba24768928823bdb773772d355cf1c5d @x1 @u2 @x3) @x0)
     (Prims.eq2 @u2 @x1 @x0 @x3))
    :pattern ((ApplyTT (Tm_abs_ba24768928823bdb773772d355cf1c5d @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_ba24768928823bdb773772d355cf1c5d))
  :named interpretation_Tm_abs_ba24768928823bdb773772d355cf1c5d))
; interpretation_Tm_abs_bbe35688f65597ca47397731b7dbee6c
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.pcm_of; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (Tm_abs_bbe35688f65597ca47397731b7dbee6c @x3 @u4 @x5) @x0) @x1) @x2)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (FStar.Algebra.CommMonoid.__proj__CM__item__associativity@tok @u4) @x3)
         @x5)
        @x0)
       @x1)
      @x2))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (Tm_abs_bbe35688f65597ca47397731b7dbee6c @x3 @u4 @x5) @x0) @x1) @x2))
    :qid interpretation_Tm_abs_bbe35688f65597ca47397731b7dbee6c))
  :named interpretation_Tm_abs_bbe35688f65597ca47397731b7dbee6c))
; interpretation_Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.nat_plus_cm; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(23,26-23,31); use=Pulse.Lib.PCM.MonoidShares.fst(23,26-23,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76 @x0) @x1)
     (Prims.op_Addition @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76 @x0) @x1))
    :qid interpretation_Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76))
  :named interpretation_Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76))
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
; kinding_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.nat_plus_cm; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! (HasType Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba (Tm_type U_zero))
  :named kinding_Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba))
; kinding_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
; kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,18-65,27); use=FStar.PCM.fst(63,4-65,27)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
  :named kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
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
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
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
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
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
; tot_fun_Tm_abs_3d3fca0def3c3ff29f90191a5d89185e
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.pcm_of; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (and
     (IsTotFun (Tm_abs_3d3fca0def3c3ff29f90191a5d89185e @x0 @u1 @x2))
     ;; def=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47); use=Pulse.Lib.PCM.MonoidShares.fst(16,26-16,47)
     (forall ((@x3 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_3d3fca0def3c3ff29f90191a5d89185e @x0 @u1 @x2) @x3))
       :pattern ((ApplyTT (Tm_abs_3d3fca0def3c3ff29f90191a5d89185e @x0 @u1 @x2) @x3))
       :qid tot_fun_Tm_abs_3d3fca0def3c3ff29f90191a5d89185e.1)))
    :pattern ((Tm_abs_3d3fca0def3c3ff29f90191a5d89185e @x0 @u1 @x2))
    :qid tot_fun_Tm_abs_3d3fca0def3c3ff29f90191a5d89185e))
  :named tot_fun_Tm_abs_3d3fca0def3c3ff29f90191a5d89185e))
; tot_fun_Tm_abs_5a421bbb8ce55b9112f9c32d6a4285f6
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.nat_plus_cm; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! (IsTotFun Tm_abs_5a421bbb8ce55b9112f9c32d6a4285f6)
  :named tot_fun_Tm_abs_5a421bbb8ce55b9112f9c32d6a4285f6))
; tot_fun_Tm_abs_739aab600d51cfe9cde739f9f13c2449
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.nat_plus_cm; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! (and
   (IsTotFun Tm_abs_739aab600d51cfe9cde739f9f13c2449)
   ;; def=Pulse.Lib.PCM.MonoidShares.fst(23,61-23,63); use=Pulse.Lib.PCM.MonoidShares.fst(23,61-23,63)
   (forall ((@x0 Term))
    (! (IsTotFun (ApplyTT Tm_abs_739aab600d51cfe9cde739f9f13c2449 @x0))
     :pattern ((ApplyTT Tm_abs_739aab600d51cfe9cde739f9f13c2449 @x0))
     :qid tot_fun_Tm_abs_739aab600d51cfe9cde739f9f13c2449)))
  :named tot_fun_Tm_abs_739aab600d51cfe9cde739f9f13c2449))
; tot_fun_Tm_abs_ad57281ed191e5ad3eaa8c4e9cd38e13
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.pcm_of; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(15,23-15,42); use=Pulse.Lib.PCM.MonoidShares.fst(15,23-15,42)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (IsTotFun (Tm_abs_ad57281ed191e5ad3eaa8c4e9cd38e13 @x0 @u1 @x2))
    :pattern ((Tm_abs_ad57281ed191e5ad3eaa8c4e9cd38e13 @x0 @u1 @x2))
    :qid tot_fun_Tm_abs_ad57281ed191e5ad3eaa8c4e9cd38e13))
  :named tot_fun_Tm_abs_ad57281ed191e5ad3eaa8c4e9cd38e13))
; tot_fun_Tm_abs_bbe35688f65597ca47397731b7dbee6c
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.pcm_of; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (and
     (IsTotFun (Tm_abs_bbe35688f65597ca47397731b7dbee6c @x0 @u1 @x2))
     ;; def=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49); use=Pulse.Lib.PCM.MonoidShares.fst(17,28-17,49)
     (forall ((@x3 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_bbe35688f65597ca47397731b7dbee6c @x0 @u1 @x2) @x3))
       :pattern ((ApplyTT (Tm_abs_bbe35688f65597ca47397731b7dbee6c @x0 @u1 @x2) @x3))
       :qid tot_fun_Tm_abs_bbe35688f65597ca47397731b7dbee6c.1)))
    :pattern ((Tm_abs_bbe35688f65597ca47397731b7dbee6c @x0 @u1 @x2))
    :qid tot_fun_Tm_abs_bbe35688f65597ca47397731b7dbee6c))
  :named tot_fun_Tm_abs_bbe35688f65597ca47397731b7dbee6c))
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
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.nat_plus_cm; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(22,4-22,15); use=Pulse.Lib.PCM.MonoidShares.fst(22,4-22,15)
  (forall ((@u0 Dummy_sort))
   (! (HasType
     (Pulse.Lib.PCM.MonoidShares.nat_plus_cm @u0)
     (FStar.Algebra.CommMonoid.cm U_zero Prims.nat))
    :pattern ((Pulse.Lib.PCM.MonoidShares.nat_plus_cm @u0))
    :qid typing_Pulse.Lib.PCM.MonoidShares.nat_plus_cm))
  :named typing_Pulse.Lib.PCM.MonoidShares.nat_plus_cm))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.pcm_of; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(6,4-6,10); use=Pulse.Lib.PCM.MonoidShares.fst(6,4-6,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.cm @u0 @x1))
      (HasType @x3 @x1))
     (HasType (Pulse.Lib.PCM.MonoidShares.pcm_of @u0 @x1 @x2 @x3) (FStar.PCM.pcm @u0 @x1)))
    :pattern ((Pulse.Lib.PCM.MonoidShares.pcm_of @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.PCM.MonoidShares.pcm_of))
  :named typing_Pulse.Lib.PCM.MonoidShares.pcm_of))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.pcm_of_nat; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(25,4-25,14); use=Pulse.Lib.PCM.MonoidShares.fst(25,4-25,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (HasType (Pulse.Lib.PCM.MonoidShares.pcm_of_nat @x0) (FStar.PCM.pcm U_zero Prims.nat)))
    :pattern ((Pulse.Lib.PCM.MonoidShares.pcm_of_nat @x0))
    :qid typing_Pulse.Lib.PCM.MonoidShares.pcm_of_nat))
  :named typing_Pulse.Lib.PCM.MonoidShares.pcm_of_nat))
; typing_Tm_abs_a3c18b5863130620edc6443d9d19b500
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.pcm_of; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(9,31-9,35); use=Pulse.Lib.PCM.MonoidShares.fst(9,31-9,35)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_abs_a3c18b5863130620edc6443d9d19b500 @x0 @u1)
     (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1))
    :pattern ((Tm_abs_a3c18b5863130620edc6443d9d19b500 @x0 @u1))
    :qid typing_Tm_abs_a3c18b5863130620edc6443d9d19b500))
  :named typing_Tm_abs_a3c18b5863130620edc6443d9d19b500))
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
; typing_Tm_abs_ba24768928823bdb773772d355cf1c5d
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.pcm_of; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! ;; def=Pulse.Lib.PCM.MonoidShares.fst(19,23-19,29); use=Pulse.Lib.PCM.MonoidShares.fst(19,23-19,29)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_ba24768928823bdb773772d355cf1c5d @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_ba24768928823bdb773772d355cf1c5d @x0 @u1 @x2))
    :qid typing_Tm_abs_ba24768928823bdb773772d355cf1c5d))
  :named typing_Tm_abs_ba24768928823bdb773772d355cf1c5d))
; typing_Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76
;;; Fact-ids: Name Pulse.Lib.PCM.MonoidShares.nat_plus_cm; Namespace Pulse.Lib.PCM.MonoidShares
(assert
 (! (HasType Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76 Tm_arrow_2bb228db8432d0cdc106cb64c22e55ba)
  :named typing_Tm_abs_cfa108ea2e44f8f80ea74d6b8d851c76))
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

; Encoding query formula : forall (x: Prims.nat) (u318: Prims.nat) (v: Prims.nat) (w: Prims.nat).
;   (* - Could not prove post-condition *)
;   forall (b: FStar.PCM.pcm Prims.nat).
;     Pulse.Lib.PCM.MonoidShares.pcm_of_nat x == b ==>
;     (b.refine u318 ==> u318 == x) /\
;     (forall (pure_result: Prims.unit).
;         (b.refine u318 ==> u318 == x) ==>
;         v + w >= 0 /\
;         (forall (any_result: Prims.prop).
;             (FStar.PCM.compatible b (v + w) x ==> v + w <= x) == any_result ==>
;             FStar.PCM.compatible b (v + w) x ==> v + w <= x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let test’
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
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.nat)
       (HasType @x2 Prims.nat)
       (HasType @x3 Prims.nat))
      ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.MonoidShares.fst(26,30-29,48)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (FStar.PCM.pcm U_zero Prims.nat))
          ;; def=Pulse.Lib.PCM.MonoidShares.fst(27,6-27,22); use=Pulse.Lib.PCM.MonoidShares.fst(27,6-27,22)
          (= (Pulse.Lib.PCM.MonoidShares.pcm_of_nat @x0) @x4))
         ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.PCM.MonoidShares.fst(28,2-28,8)
         (and
          (implies
           ;; def=Pulse.Lib.PCM.MonoidShares.fst(28,10-28,20); use=Pulse.Lib.PCM.MonoidShares.fst(28,2-28,8)
           (Valid
            ;; def=Pulse.Lib.PCM.MonoidShares.fst(28,10-28,20); use=Pulse.Lib.PCM.MonoidShares.fst(28,2-28,8)
            (ApplyTT
             (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok U_zero) Prims.nat) @x4)
             @x1))
           ;; def=Pulse.Lib.PCM.MonoidShares.fst(28,25-28,31); use=Pulse.Lib.PCM.MonoidShares.fst(28,2-28,8)
           (or
            label_1
            ;; def=Pulse.Lib.PCM.MonoidShares.fst(28,25-28,31); use=Pulse.Lib.PCM.MonoidShares.fst(28,2-28,8)
            (= @x1 @x0)))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.MonoidShares.fst(28,2-28,8)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.unit)
              ;; def=Pulse.Lib.PCM.MonoidShares.fst(28,9-28,32); use=Pulse.Lib.PCM.MonoidShares.fst(28,2-28,8)
              (implies
               ;; def=Pulse.Lib.PCM.MonoidShares.fst(28,10-28,20); use=Pulse.Lib.PCM.MonoidShares.fst(28,2-28,8)
               (Valid
                ;; def=Pulse.Lib.PCM.MonoidShares.fst(28,10-28,20); use=Pulse.Lib.PCM.MonoidShares.fst(28,2-28,8)
                (ApplyTT
                 (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok U_zero) Prims.nat) @x4)
                 @x1))
               ;; def=Pulse.Lib.PCM.MonoidShares.fst(28,25-28,31); use=Pulse.Lib.PCM.MonoidShares.fst(28,2-28,8)
               (= @x1 @x0)))
             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.MonoidShares.fst(26,30-29,48)
             (and
              ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.PCM.MonoidShares.fst(29,23-29,30)
              (or
               label_2
               ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.PCM.MonoidShares.fst(29,23-29,30)
               (>= (BoxInt_proj_0 (Prims.op_Addition @x2 @x3)) (BoxInt_proj_0 (BoxInt 0))))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.MonoidShares.fst(26,30-29,48)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 Prims.prop)
                  ;; def=Prims.fst(620,13-620,14); use=Pulse.Lib.PCM.MonoidShares.fst(26,30-29,48)
                  (=
                   (Prims.l_imp
                    (FStar.PCM.compatible U_zero Prims.nat @x4 (Prims.op_Addition @x2 @x3) @x0)
                    (Prims.b2t (Prims.op_LessThanOrEqual (Prims.op_Addition @x2 @x3) @x0)))
                   @x6)
                  ;; def=Pulse.Lib.PCM.MonoidShares.fst(29,10-29,32); use=Pulse.Lib.PCM.MonoidShares.fst(29,2-29,8)
                  (Valid
                   ;; def=Pulse.Lib.PCM.MonoidShares.fst(29,10-29,32); use=Pulse.Lib.PCM.MonoidShares.fst(29,2-29,8)
                   (FStar.PCM.compatible U_zero Prims.nat @x4 (Prims.op_Addition @x2 @x3) @x0)))
                 ;; def=Pulse.Lib.PCM.MonoidShares.fst(29,37-29,47); use=Pulse.Lib.PCM.MonoidShares.fst(29,2-29,8)
                 (or
                  label_3
                  ;; def=Pulse.Lib.PCM.MonoidShares.fst(29,37-29,47); use=Pulse.Lib.PCM.MonoidShares.fst(29,2-29,8)
                  (<= (BoxInt_proj_0 (Prims.op_Addition @x2 @x3)) (BoxInt_proj_0 @x0))))
                :qid @query.3))))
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

; QUERY ID: (Pulse.Lib.PCM.MonoidShares.test, 1)
; STATUS: unsat
