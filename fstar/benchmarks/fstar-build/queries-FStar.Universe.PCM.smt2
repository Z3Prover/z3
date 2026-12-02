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
(declare-fun FStar.PCM.__proj__Mkpcm__item__assoc (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__assoc@tok (Universe) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__assoc_r (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__assoc_r@tok (Universe) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__comm (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__comm@tok (Universe) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__p (Universe Term Term) Term)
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
(declare-fun FStar.Universe.downgrade_val (Universe Universe Term Term) Term)
(declare-fun FStar.Universe.raise_t (Universe Universe Term) Term)
(declare-fun FStar.Universe.raise_val (Universe Universe Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
; projectee: pcm a -> lem_assoc_r projectee.p
(declare-fun Tm_arrow_06d2907cbb5863ab73048851a76ab80b (Universe) Term)
; x: a -> y: a -> z: a{p.composable y z /\ p.composable x (p.op y z)}   -> FStar.Pervasives.Lemma     (ensures p.composable x y /\ p.composable (p.op x y) z /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d (Term Universe Term) Term)
; x: a -> FStar.Pervasives.Lemma (ensures p.composable x p.one /\ p.op x p.one == x)
(declare-fun Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e (Term Universe Term) Term)
; projectee: pcm a -> lem_commutative projectee.p
(declare-fun Tm_arrow_62d86040895b3df6489c87f48a2a09f7 (Universe) Term)
; projectee: pcm' a -> x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_b3fac581c29dc335883c32c911e60a35 (Universe) Term)
; projectee: pcm' a -> symrel a
(declare-fun Tm_arrow_c71e8e57f344346f459228466fb8d275 (Universe) Term)
; projectee: pcm a -> lem_assoc_l projectee.p
(declare-fun Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd (Universe) Term)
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
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
; interpretation_Tm_arrow_06d2907cbb5863ab73048851a76ab80b
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-73,24); use=FStar.PCM.fst(69,5-73,24)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_06d2907cbb5863ab73048851a76ab80b @u1))
     (and
      ;; def=FStar.PCM.fst(69,5-73,24); use=FStar.PCM.fst(69,5-73,24)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (FStar.PCM.lem_assoc_r @u1 @x2 (FStar.PCM.__proj__Mkpcm__item__p @u1 @x2 @x3))))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_06d2907cbb5863ab73048851a76ab80b.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(69,5-73,24); use=FStar.PCM.fst(69,5-73,24)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_06d2907cbb5863ab73048851a76ab80b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_06d2907cbb5863ab73048851a76ab80b @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_06d2907cbb5863ab73048851a76ab80b))
  :named FStar.PCM_interpretation_Tm_arrow_06d2907cbb5863ab73048851a76ab80b))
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
; interpretation_Tm_arrow_62d86040895b3df6489c87f48a2a09f7
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__comm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-71,24); use=FStar.PCM.fst(69,5-71,24)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_62d86040895b3df6489c87f48a2a09f7 @u1))
     (and
      ;; def=FStar.PCM.fst(69,5-71,24); use=FStar.PCM.fst(69,5-71,24)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (FStar.PCM.lem_commutative @u1 @x2 (FStar.PCM.__proj__Mkpcm__item__p @u1 @x2 @x3))))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_62d86040895b3df6489c87f48a2a09f7.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(69,5-71,24); use=FStar.PCM.fst(69,5-71,24)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_62d86040895b3df6489c87f48a2a09f7.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_62d86040895b3df6489c87f48a2a09f7 @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_62d86040895b3df6489c87f48a2a09f7))
  :named FStar.PCM_interpretation_Tm_arrow_62d86040895b3df6489c87f48a2a09f7))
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
; interpretation_Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-72,22); use=FStar.PCM.fst(69,5-72,22)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd @u1))
     (and
      ;; def=FStar.PCM.fst(69,5-72,22); use=FStar.PCM.fst(69,5-72,22)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (FStar.PCM.lem_assoc_l @u1 @x2 (FStar.PCM.__proj__Mkpcm__item__p @u1 @x2 @x3))))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(69,5-72,22); use=FStar.PCM.fst(69,5-72,22)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd))
  :named FStar.PCM_interpretation_Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd))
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
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(72,2-72,7); use=FStar.PCM.fst(72,2-72,7)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm__item__assoc@tok @u0)
     (Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm__item__assoc))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm__item__assoc))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(73,2-73,9); use=FStar.PCM.fst(73,2-73,9)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm__item__assoc_r@tok @u0)
     (Tm_arrow_06d2907cbb5863ab73048851a76ab80b @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc_r@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm__item__assoc_r))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm__item__assoc_r))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__comm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(71,2-71,6); use=FStar.PCM.fst(71,2-71,6)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm__item__comm@tok @u0)
     (Tm_arrow_62d86040895b3df6489c87f48a2a09f7 @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__comm@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm__item__comm))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm__item__comm))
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
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; kinding_Tm_arrow_06d2907cbb5863ab73048851a76ab80b
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-73,24); use=FStar.PCM.fst(69,5-73,24)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_06d2907cbb5863ab73048851a76ab80b @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_06d2907cbb5863ab73048851a76ab80b @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_06d2907cbb5863ab73048851a76ab80b))
  :named kinding_Tm_arrow_06d2907cbb5863ab73048851a76ab80b))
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
; kinding_Tm_arrow_62d86040895b3df6489c87f48a2a09f7
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__comm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-71,24); use=FStar.PCM.fst(69,5-71,24)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_62d86040895b3df6489c87f48a2a09f7 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_62d86040895b3df6489c87f48a2a09f7 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_62d86040895b3df6489c87f48a2a09f7))
  :named kinding_Tm_arrow_62d86040895b3df6489c87f48a2a09f7))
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
; kinding_Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-72,22); use=FStar.PCM.fst(69,5-72,22)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd))
  :named kinding_Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd))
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
; Lemma: FStar.Universe.downgrade_val_raise_val
;;; Fact-ids: Name FStar.Universe.downgrade_val_raise_val; Namespace FStar.Universe
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 @x2))
     ;; def=FStar.Universe.fsti(37,2-37,44); use=FStar.Universe.fsti(37,2-37,44)
     (= (FStar.Universe.downgrade_val @u0 @u1 @x2 (FStar.Universe.raise_val @u0 @u1 @x2 @x3)) @x3))
    :pattern ((FStar.Universe.downgrade_val @u0 @u1 @x2 (FStar.Universe.raise_val @u0 @u1 @x2 @x3)))
    :qid lemma_FStar.Universe.downgrade_val_raise_val))
  :named lemma_FStar.Universe.downgrade_val_raise_val))
; Lemma: FStar.Universe.raise_val_downgrade_val
;;; Fact-ids: Name FStar.Universe.raise_val_downgrade_val; Namespace FStar.Universe
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (FStar.Universe.raise_t @u0 @u1 @x2)))
     ;; def=FStar.Universe.fsti(44,2-44,36); use=FStar.Universe.fsti(44,2-44,36)
     (= (FStar.Universe.raise_val @u0 @u1 @x2 (FStar.Universe.downgrade_val @u0 @u1 @x2 @x3)) @x3))
    :pattern ((FStar.Universe.raise_val @u0 @u1 @x2 (FStar.Universe.downgrade_val @u0 @u1 @x2 @x3)))
    :qid lemma_FStar.Universe.raise_val_downgrade_val))
  :named lemma_FStar.Universe.raise_val_downgrade_val))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(72,2-72,7); use=FStar.PCM.fst(72,2-72,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__assoc @u0 @x1 @x2) (FStar.PCM.Mkpcm_@assoc @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@assoc))
  :named proj_equation_FStar.PCM.Mkpcm_@assoc))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(73,2-73,9); use=FStar.PCM.fst(73,2-73,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__assoc_r @u0 @x1 @x2) (FStar.PCM.Mkpcm_@assoc_r @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc_r @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@assoc_r))
  :named proj_equation_FStar.PCM.Mkpcm_@assoc_r))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__comm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(71,2-71,6); use=FStar.PCM.fst(71,2-71,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__comm @u0 @x1 @x2) (FStar.PCM.Mkpcm_@comm @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__comm @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@comm))
  :named proj_equation_FStar.PCM.Mkpcm_@comm))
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
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(72,2-72,7); use=FStar.PCM.fst(72,2-72,7)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(72,2-72,7); use=FStar.PCM.fst(72,2-72,7)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__assoc@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm__item__assoc @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__assoc@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__assoc.1))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__assoc))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm__item__assoc))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(73,2-73,9); use=FStar.PCM.fst(73,2-73,9)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(73,2-73,9); use=FStar.PCM.fst(73,2-73,9)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__assoc_r@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm__item__assoc_r @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__assoc_r@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc_r @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__assoc_r.1))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc_r@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__assoc_r))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm__item__assoc_r))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__comm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(71,2-71,6); use=FStar.PCM.fst(71,2-71,6)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(71,2-71,6); use=FStar.PCM.fst(71,2-71,6)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__comm@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm__item__comm @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__comm@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm__item__comm @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__comm.1))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__comm@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__comm))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm__item__comm))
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
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(72,2-72,7); use=FStar.PCM.fst(72,2-72,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType
      (FStar.PCM.__proj__Mkpcm__item__assoc @u0 @x1 @x2)
      (FStar.PCM.lem_assoc_l @u0 @x1 (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__assoc))
  :named typing_FStar.PCM.__proj__Mkpcm__item__assoc))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(73,2-73,9); use=FStar.PCM.fst(73,2-73,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType
      (FStar.PCM.__proj__Mkpcm__item__assoc_r @u0 @x1 @x2)
      (FStar.PCM.lem_assoc_r @u0 @x1 (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc_r @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__assoc_r))
  :named typing_FStar.PCM.__proj__Mkpcm__item__assoc_r))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__comm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(71,2-71,6); use=FStar.PCM.fst(71,2-71,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType
      (FStar.PCM.__proj__Mkpcm__item__comm @u0 @x1 @x2)
      (FStar.PCM.lem_commutative @u0 @x1 (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__comm @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__comm))
  :named typing_FStar.PCM.__proj__Mkpcm__item__comm))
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
;;; Fact-ids: Name FStar.Universe.downgrade_val; Namespace FStar.Universe
(assert
 (! ;; def=FStar.Universe.fsti(31,4-31,17); use=FStar.Universe.fsti(31,4-31,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (FStar.Universe.raise_t @u0 @u1 @x2)))
     (HasType (FStar.Universe.downgrade_val @u0 @u1 @x2 @x3) @x2))
    :pattern ((FStar.Universe.downgrade_val @u0 @u1 @x2 @x3))
    :qid typing_FStar.Universe.downgrade_val))
  :named typing_FStar.Universe.downgrade_val))
; free var typing
;;; Fact-ids: Name FStar.Universe.raise_t; Namespace FStar.Universe
(assert
 (! ;; def=FStar.Universe.fsti(25,4-25,11); use=FStar.Universe.fsti(25,4-25,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasType @x2 (Tm_type @u0))
     (HasType (FStar.Universe.raise_t @u0 @u1 @x2) (Tm_type (U_max @u0 @u1))))
    :pattern ((FStar.Universe.raise_t @u0 @u1 @x2))
    :qid typing_FStar.Universe.raise_t))
  :named typing_FStar.Universe.raise_t))
; free var typing
;;; Fact-ids: Name FStar.Universe.raise_val; Namespace FStar.Universe
(assert
 (! ;; def=FStar.Universe.fsti(28,4-28,13); use=FStar.Universe.fsti(28,4-28,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 @x2))
     (HasType (FStar.Universe.raise_val @u0 @u1 @x2 @x3) (FStar.Universe.raise_t @u0 @u1 @x2)))
    :pattern ((FStar.Universe.raise_val @u0 @u1 @x2 @x3))
    :qid typing_FStar.Universe.raise_val))
  :named typing_FStar.Universe.raise_val))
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
(declare-fun a () Universe)
; universe local constant
(declare-fun b () Universe)
(declare-fun label_36 () Bool)
(declare-fun label_35 () Bool)
(declare-fun label_34 () Bool)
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



(declare-fun Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.Universe.PCM.fst(28,13-30,37)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a @u0 @u1 @x2 @x3 @x4)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a @u0 @u1 @x2 @x3 @x4)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a))
  :named refinement_kinding_Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.Universe.PCM.fst(28,13-30,37)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Universe.raise_t @u2 @u3 @x4))
      ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(28,38-28,88)
      (Valid
       ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(28,38-28,88)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x4)
          (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5))
         (FStar.Universe.downgrade_val @u2 @u3 @x4 @x6))
        (FStar.Universe.downgrade_val @u2 @u3 @x4 @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a))
  :named refinement_interpretation_Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a))
; haseq for Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.Universe.PCM.fst(28,13-30,37)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Universe.raise_t @u0 @u1 @x2))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u0 @u1) (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_16a8b0ba0d993f35b4e8a336de0a703a))
  :named haseqTm_refine_16a8b0ba0d993f35b4e8a336de0a703a))



; x: raise_t a -> y: raise_t a {p.p.composable (downgrade_val x) (downgrade_val y)} -> raise_t a
(declare-fun Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97 (Universe Universe Term Term) Term)
; kinding_Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.Universe.PCM.fst(27,6-36,53)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97 @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType (Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97 @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97))
  :named kinding_Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.Universe.PCM.fst(27,6-36,53)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97 @u2 @u3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97 @u2 @u3 @x4 @x5)))
    :qid FStar.Universe.PCM_pre_typing_Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97))
  :named FStar.Universe.PCM_pre_typing_Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97))
; interpretation_Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.Universe.PCM.fst(27,6-36,53)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97 @u1 @u2 @x3 @x4))
     (and
      ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.Universe.PCM.fst(27,6-36,53)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 (FStar.Universe.raise_t @u1 @u2 @x3))
          (HasType @x6 (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a @u1 @u2 @x3 @x4 @x5)))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) (FStar.Universe.raise_t @u1 @u2 @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.Universe.PCM_interpretation_Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.Universe.PCM.fst(27,6-36,53)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 (FStar.Universe.raise_t @u1 @u2 @x3)) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Universe.PCM_interpretation_Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97 @u1 @u2 @x3 @x4)))
    :qid FStar.Universe.PCM_interpretation_Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97))
  :named FStar.Universe.PCM_interpretation_Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97))






; x: raise_t a -> y: raise_t a -> prop
(declare-fun Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74 (Universe Universe Term) Term)
; kinding_Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Universe.fsti(31,37-31,54); use=FStar.Universe.PCM.fst(32,25-32,67)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74 @u0 @u1 @x2) (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType (Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74 @u0 @u1 @x2) (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74))
  :named kinding_Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Universe.fsti(31,37-31,54); use=FStar.Universe.PCM.fst(32,25-32,67)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74 @u2 @u3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74 @u2 @u3 @x4)))
    :qid FStar.Universe.PCM_pre_typing_Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74))
  :named FStar.Universe.PCM_pre_typing_Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74))
; interpretation_Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Universe.fsti(31,37-31,54); use=FStar.Universe.PCM.fst(32,25-32,67)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74 @u1 @u2 @x3))
     (and
      ;; def=FStar.Universe.fsti(31,37-31,54); use=FStar.Universe.PCM.fst(32,25-32,67)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (FStar.Universe.raise_t @u1 @u2 @x3))
          (HasType @x5 (FStar.Universe.raise_t @u1 @u2 @x3)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Universe.PCM_interpretation_Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74.1))
      (IsTotFun @x0)
      ;; def=FStar.Universe.fsti(31,37-31,54); use=FStar.Universe.PCM.fst(32,25-32,67)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (FStar.Universe.raise_t @u1 @u2 @x3)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Universe.PCM_interpretation_Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74 @u1 @u2 @x3)))
    :qid FStar.Universe.PCM_interpretation_Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74))
  :named FStar.Universe.PCM_interpretation_Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74))
(declare-fun Tm_abs_7c0765b772565feca45f0a55f435abb3 (Universe Universe Term Term) Term)
; typing_Tm_abs_7c0765b772565feca45f0a55f435abb3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(32,25-32,67)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_7c0765b772565feca45f0a55f435abb3 @u0 @u1 @x2 @x3)
     (Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74 @u0 @u1 @x2))
    :pattern ((Tm_abs_7c0765b772565feca45f0a55f435abb3 @u0 @u1 @x2 @x3))
    :qid typing_Tm_abs_7c0765b772565feca45f0a55f435abb3))
  :named typing_Tm_abs_7c0765b772565feca45f0a55f435abb3))
; interpretation_Tm_abs_7c0765b772565feca45f0a55f435abb3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(32,25-32,67)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_7c0765b772565feca45f0a55f435abb3 @u2 @u3 @x4 @x5) @x0) @x1)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x4)
        (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5))
       (FStar.Universe.downgrade_val @u2 @u3 @x4 @x0))
      (FStar.Universe.downgrade_val @u2 @u3 @x4 @x1)))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_7c0765b772565feca45f0a55f435abb3 @u2 @u3 @x4 @x5) @x0) @x1))
    :qid interpretation_Tm_abs_7c0765b772565feca45f0a55f435abb3))
  :named interpretation_Tm_abs_7c0765b772565feca45f0a55f435abb3))





; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_a2d549f87087e7ac1bb6c15707c69521))
  :named @kick_partial_app_a2d549f87087e7ac1bb6c15707c69521))



(declare-fun Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 (Universe Universe Term Term) Term)
; typing_Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Universe.PCM.fst(29,30-29,84); use=FStar.Universe.PCM.fst(29,30-29,84)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 @u0 @u1 @x2 @x3)
     (Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97 @u0 @u1 @x2 @x3))
    :pattern ((Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 @u0 @u1 @x2 @x3))
    :qid typing_Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97))
  :named typing_Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97))
; interpretation_Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Universe.PCM.fst(29,30-29,84); use=FStar.Universe.PCM.fst(29,30-29,84)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 @u2 @u3 @x4 @x5) @x0) @x1)
     (FStar.Universe.raise_val
      @u2
      @u3
      @x4
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x4)
         (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5))
        (FStar.Universe.downgrade_val @u2 @u3 @x4 @x0))
       (FStar.Universe.downgrade_val @u2 @u3 @x4 @x1))))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 @u2 @u3 @x4 @x5) @x0) @x1))
    :qid interpretation_Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97))
  :named interpretation_Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_f7049801d7639af4f1363634568713ec))
  :named @kick_partial_app_f7049801d7639af4f1363634568713ec))
(declare-fun Tm_refine_a7be9b77110ec7c26b0a4f20038581d5 (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=FStar.Universe.PCM.fst(27,6-36,53)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_a7be9b77110ec7c26b0a4f20038581d5 @u0 @u1 @x2 @x3 @x4)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_a7be9b77110ec7c26b0a4f20038581d5 @u0 @u1 @x2 @x3 @x4)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_a7be9b77110ec7c26b0a4f20038581d5))
  :named refinement_kinding_Tm_refine_a7be9b77110ec7c26b0a4f20038581d5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=FStar.Universe.PCM.fst(27,6-36,53)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a7be9b77110ec7c26b0a4f20038581d5 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Universe.raise_t @u2 @u3 @x4))
      ;; def=FStar.PCM.fst(37,6-37,22); use=FStar.Universe.PCM.fst(27,6-36,53)
      (Valid
       ;; def=FStar.PCM.fst(37,6-37,22); use=FStar.Universe.PCM.fst(27,6-36,53)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm___item__composable@tok (U_max @u2 @u3))
           (FStar.Universe.raise_t @u2 @u3 @x4))
          (FStar.PCM.Mkpcm_
           (U_max @u2 @u3)
           (FStar.Universe.raise_t @u2 @u3 @x4)
           (Tm_abs_7c0765b772565feca45f0a55f435abb3 @u2 @u3 @x4 @x5)
           (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 @u2 @u3 @x4 @x5)
           (FStar.Universe.raise_val
            @u2
            @u3
            @x4
            (FStar.PCM.__proj__Mkpcm___item__one
             @u2
             @x4
             (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5)))))
         @x6)
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_a7be9b77110ec7c26b0a4f20038581d5 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_a7be9b77110ec7c26b0a4f20038581d5))
  :named refinement_interpretation_Tm_refine_a7be9b77110ec7c26b0a4f20038581d5))
; haseq for Tm_refine_a7be9b77110ec7c26b0a4f20038581d5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=FStar.Universe.PCM.fst(27,6-36,53)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_refine_a7be9b77110ec7c26b0a4f20038581d5 @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Universe.raise_t @u0 @u1 @x2))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u0 @u1) (Tm_refine_a7be9b77110ec7c26b0a4f20038581d5 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_a7be9b77110ec7c26b0a4f20038581d5))
  :named haseqTm_refine_a7be9b77110ec7c26b0a4f20038581d5))


(declare-fun Tm_refine_4dc0db20ce982e835fa3bce405185879 (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=FStar.Universe.PCM.fst(32,25-32,67)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_4dc0db20ce982e835fa3bce405185879 @u0 @u1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_4dc0db20ce982e835fa3bce405185879 @u0 @u1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_4dc0db20ce982e835fa3bce405185879))
  :named refinement_kinding_Tm_refine_4dc0db20ce982e835fa3bce405185879))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=FStar.Universe.PCM.fst(32,25-32,67)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4dc0db20ce982e835fa3bce405185879 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=FStar.PCM.fst(37,6-37,22); use=FStar.Universe.PCM.fst(32,25-32,67)
      (Valid
       ;; def=FStar.PCM.fst(37,6-37,22); use=FStar.Universe.PCM.fst(32,25-32,67)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x4)
          (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5))
         (FStar.Universe.downgrade_val @u2 @u3 @x4 @x6))
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_4dc0db20ce982e835fa3bce405185879 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_4dc0db20ce982e835fa3bce405185879))
  :named refinement_interpretation_Tm_refine_4dc0db20ce982e835fa3bce405185879))
; haseq for Tm_refine_4dc0db20ce982e835fa3bce405185879
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=FStar.Universe.PCM.fst(32,25-32,67)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_4dc0db20ce982e835fa3bce405185879 @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_4dc0db20ce982e835fa3bce405185879 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_4dc0db20ce982e835fa3bce405185879))
  :named haseqTm_refine_4dc0db20ce982e835fa3bce405185879))












; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_46b507bb8690457c56e513e808c7a0fa))
  :named @kick_partial_app_46b507bb8690457c56e513e808c7a0fa))
































































































































































(declare-fun Tm_refine_13a7a6799d81684284509c9ab2f41cef (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.Universe.PCM.fst(27,6-36,53)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_refine_13a7a6799d81684284509c9ab2f41cef @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_13a7a6799d81684284509c9ab2f41cef @u0 @u1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_13a7a6799d81684284509c9ab2f41cef))
  :named refinement_kinding_Tm_refine_13a7a6799d81684284509c9ab2f41cef))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.Universe.PCM.fst(27,6-36,53)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_13a7a6799d81684284509c9ab2f41cef @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Universe.raise_t @u2 @u3 @x4))
      ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.Universe.PCM.fst(27,6-36,53)
      (Valid
       ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.Universe.PCM.fst(27,6-36,53)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm___item__composable@tok (U_max @u2 @u3))
           (FStar.Universe.raise_t @u2 @u3 @x4))
          (FStar.PCM.Mkpcm_
           (U_max @u2 @u3)
           (FStar.Universe.raise_t @u2 @u3 @x4)
           (Tm_abs_7c0765b772565feca45f0a55f435abb3 @u2 @u3 @x4 @x5)
           (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 @u2 @u3 @x4 @x5)
           (FStar.Universe.raise_val
            @u2
            @u3
            @x4
            (FStar.PCM.__proj__Mkpcm___item__one
             @u2
             @x4
             (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5)))))
         @x6)
        @x1))
      ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.Universe.PCM.fst(27,6-36,53)
      (Valid
       ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.Universe.PCM.fst(27,6-36,53)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm___item__composable@tok (U_max @u2 @u3))
           (FStar.Universe.raise_t @u2 @u3 @x4))
          (FStar.PCM.Mkpcm_
           (U_max @u2 @u3)
           (FStar.Universe.raise_t @u2 @u3 @x4)
           (Tm_abs_7c0765b772565feca45f0a55f435abb3 @u2 @u3 @x4 @x5)
           (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 @u2 @u3 @x4 @x5)
           (FStar.Universe.raise_val
            @u2
            @u3
            @x4
            (FStar.PCM.__proj__Mkpcm___item__one
             @u2
             @x4
             (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5)))))
         @x7)
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (FStar.PCM.__proj__Mkpcm___item__op@tok (U_max @u2 @u3))
            (FStar.Universe.raise_t @u2 @u3 @x4))
           (FStar.PCM.Mkpcm_
            (U_max @u2 @u3)
            (FStar.Universe.raise_t @u2 @u3 @x4)
            (Tm_abs_7c0765b772565feca45f0a55f435abb3 @u2 @u3 @x4 @x5)
            (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 @u2 @u3 @x4 @x5)
            (FStar.Universe.raise_val
             @u2
             @u3
             @x4
             (FStar.PCM.__proj__Mkpcm___item__one
              @u2
              @x4
              (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5)))))
          @x6)
         @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_13a7a6799d81684284509c9ab2f41cef @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_13a7a6799d81684284509c9ab2f41cef))
  :named refinement_interpretation_Tm_refine_13a7a6799d81684284509c9ab2f41cef))
; haseq for Tm_refine_13a7a6799d81684284509c9ab2f41cef
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.Universe.PCM.fst(27,6-36,53)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max @u0 @u1)
       (Tm_refine_13a7a6799d81684284509c9ab2f41cef @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Universe.raise_t @u0 @u1 @x2))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max @u0 @u1)
        (Tm_refine_13a7a6799d81684284509c9ab2f41cef @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_13a7a6799d81684284509c9ab2f41cef))
  :named haseqTm_refine_13a7a6799d81684284509c9ab2f41cef))






(declare-fun Tm_refine_94baf4592b26b3c71d18513f8cd51706 (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.Universe.PCM.fst(33,28-33,89)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_94baf4592b26b3c71d18513f8cd51706 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_94baf4592b26b3c71d18513f8cd51706 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_94baf4592b26b3c71d18513f8cd51706))
  :named refinement_kinding_Tm_refine_94baf4592b26b3c71d18513f8cd51706))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.Universe.PCM.fst(33,28-33,89)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_94baf4592b26b3c71d18513f8cd51706 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.Universe.PCM.fst(33,28-33,89)
      (Valid
       ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.Universe.PCM.fst(33,28-33,89)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x4)
          (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5))
         (FStar.Universe.downgrade_val @u2 @u3 @x4 @x6))
        @x1))
      ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.Universe.PCM.fst(33,28-33,89)
      (Valid
       ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.Universe.PCM.fst(33,28-33,89)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x4)
          (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5))
         (FStar.Universe.downgrade_val @u2 @u3 @x4 @x7))
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x4)
           (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5))
          (FStar.Universe.downgrade_val @u2 @u3 @x4 @x6))
         @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_94baf4592b26b3c71d18513f8cd51706 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_94baf4592b26b3c71d18513f8cd51706))
  :named refinement_interpretation_Tm_refine_94baf4592b26b3c71d18513f8cd51706))
; haseq for Tm_refine_94baf4592b26b3c71d18513f8cd51706
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.Universe.PCM.fst(33,28-33,89)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_94baf4592b26b3c71d18513f8cd51706 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_94baf4592b26b3c71d18513f8cd51706 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_94baf4592b26b3c71d18513f8cd51706))
  :named haseqTm_refine_94baf4592b26b3c71d18513f8cd51706))









































































































































































































































(declare-fun Tm_refine_537739119f03a3dcf573a946ddd55f06 (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.Universe.PCM.fst(27,6-36,53)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_refine_537739119f03a3dcf573a946ddd55f06 @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_537739119f03a3dcf573a946ddd55f06 @u0 @u1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_537739119f03a3dcf573a946ddd55f06))
  :named refinement_kinding_Tm_refine_537739119f03a3dcf573a946ddd55f06))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.Universe.PCM.fst(27,6-36,53)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_537739119f03a3dcf573a946ddd55f06 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Universe.raise_t @u2 @u3 @x4))
      ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.Universe.PCM.fst(27,6-36,53)
      (Valid
       ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.Universe.PCM.fst(27,6-36,53)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm___item__composable@tok (U_max @u2 @u3))
           (FStar.Universe.raise_t @u2 @u3 @x4))
          (FStar.PCM.Mkpcm_
           (U_max @u2 @u3)
           (FStar.Universe.raise_t @u2 @u3 @x4)
           (Tm_abs_7c0765b772565feca45f0a55f435abb3 @u2 @u3 @x4 @x5)
           (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 @u2 @u3 @x4 @x5)
           (FStar.Universe.raise_val
            @u2
            @u3
            @x4
            (FStar.PCM.__proj__Mkpcm___item__one
             @u2
             @x4
             (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5)))))
         @x6)
        @x7))
      ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.Universe.PCM.fst(27,6-36,53)
      (Valid
       ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.Universe.PCM.fst(27,6-36,53)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm___item__composable@tok (U_max @u2 @u3))
           (FStar.Universe.raise_t @u2 @u3 @x4))
          (FStar.PCM.Mkpcm_
           (U_max @u2 @u3)
           (FStar.Universe.raise_t @u2 @u3 @x4)
           (Tm_abs_7c0765b772565feca45f0a55f435abb3 @u2 @u3 @x4 @x5)
           (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 @u2 @u3 @x4 @x5)
           (FStar.Universe.raise_val
            @u2
            @u3
            @x4
            (FStar.PCM.__proj__Mkpcm___item__one
             @u2
             @x4
             (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5)))))
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.PCM.__proj__Mkpcm___item__op@tok (U_max @u2 @u3))
             (FStar.Universe.raise_t @u2 @u3 @x4))
            (FStar.PCM.Mkpcm_
             (U_max @u2 @u3)
             (FStar.Universe.raise_t @u2 @u3 @x4)
             (Tm_abs_7c0765b772565feca45f0a55f435abb3 @u2 @u3 @x4 @x5)
             (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 @u2 @u3 @x4 @x5)
             (FStar.Universe.raise_val
              @u2
              @u3
              @x4
              (FStar.PCM.__proj__Mkpcm___item__one
               @u2
               @x4
               (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5)))))
           @x6)
          @x7))
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_537739119f03a3dcf573a946ddd55f06 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_537739119f03a3dcf573a946ddd55f06))
  :named refinement_interpretation_Tm_refine_537739119f03a3dcf573a946ddd55f06))
; haseq for Tm_refine_537739119f03a3dcf573a946ddd55f06
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.Universe.PCM.fst(27,6-36,53)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max @u0 @u1)
       (Tm_refine_537739119f03a3dcf573a946ddd55f06 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Universe.raise_t @u0 @u1 @x2))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max @u0 @u1)
        (Tm_refine_537739119f03a3dcf573a946ddd55f06 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_537739119f03a3dcf573a946ddd55f06))
  :named haseqTm_refine_537739119f03a3dcf573a946ddd55f06))






(declare-fun Tm_refine_2fa62d9c352018e6041f25133c123c66 (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.Universe.PCM.fst(34,30-34,93)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_2fa62d9c352018e6041f25133c123c66 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_2fa62d9c352018e6041f25133c123c66 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_2fa62d9c352018e6041f25133c123c66))
  :named refinement_kinding_Tm_refine_2fa62d9c352018e6041f25133c123c66))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.Universe.PCM.fst(34,30-34,93)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2fa62d9c352018e6041f25133c123c66 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.Universe.PCM.fst(34,30-34,93)
      (Valid
       ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.Universe.PCM.fst(34,30-34,93)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x4)
          (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5))
         (FStar.Universe.downgrade_val @u2 @u3 @x4 @x6))
        (FStar.Universe.downgrade_val @u2 @u3 @x4 @x7)))
      ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.Universe.PCM.fst(34,30-34,93)
      (Valid
       ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.Universe.PCM.fst(34,30-34,93)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x4)
          (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5))
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x4)
            (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5))
           (FStar.Universe.downgrade_val @u2 @u3 @x4 @x6))
          (FStar.Universe.downgrade_val @u2 @u3 @x4 @x7)))
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_2fa62d9c352018e6041f25133c123c66 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_2fa62d9c352018e6041f25133c123c66))
  :named refinement_interpretation_Tm_refine_2fa62d9c352018e6041f25133c123c66))
; haseq for Tm_refine_2fa62d9c352018e6041f25133c123c66
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.Universe.PCM.fst(34,30-34,93)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_2fa62d9c352018e6041f25133c123c66 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_2fa62d9c352018e6041f25133c123c66 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_2fa62d9c352018e6041f25133c123c66))
  :named haseqTm_refine_2fa62d9c352018e6041f25133c123c66))












































































































































































; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__assoc_r @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__assoc_r@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc_r @u0 @x1 @x2))
    :qid @kick_partial_app_a2b79c8bec4f85ac93c711fc8d07fcb0))
  :named @kick_partial_app_a2b79c8bec4f85ac93c711fc8d07fcb0))
(declare-fun Tm_abs_2e0d7157fd4a3a2e08940e4ffd7da6ac (Universe Universe Term Term) Term)
; tot_fun_Tm_abs_2e0d7157fd4a3a2e08940e4ffd7da6ac
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Universe.PCM.fst(34,30-34,93); use=FStar.Universe.PCM.fst(34,30-34,93)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (and
     (IsTotFun (Tm_abs_2e0d7157fd4a3a2e08940e4ffd7da6ac @u0 @u1 @x2 @x3))
     ;; def=FStar.Universe.PCM.fst(34,30-34,93); use=FStar.Universe.PCM.fst(34,30-34,93)
     (forall ((@x4 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_2e0d7157fd4a3a2e08940e4ffd7da6ac @u0 @u1 @x2 @x3) @x4))
       :pattern ((ApplyTT (Tm_abs_2e0d7157fd4a3a2e08940e4ffd7da6ac @u0 @u1 @x2 @x3) @x4))
       :qid tot_fun_Tm_abs_2e0d7157fd4a3a2e08940e4ffd7da6ac.1)))
    :pattern ((Tm_abs_2e0d7157fd4a3a2e08940e4ffd7da6ac @u0 @u1 @x2 @x3))
    :qid tot_fun_Tm_abs_2e0d7157fd4a3a2e08940e4ffd7da6ac))
  :named tot_fun_Tm_abs_2e0d7157fd4a3a2e08940e4ffd7da6ac))
; interpretation_Tm_abs_2e0d7157fd4a3a2e08940e4ffd7da6ac
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Universe.PCM.fst(34,30-34,93); use=FStar.Universe.PCM.fst(34,30-34,93)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_2e0d7157fd4a3a2e08940e4ffd7da6ac @u3 @u4 @x5 @x6) @x0) @x1)
      @x2)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__assoc_r@tok @u3) @x5) @x6)
        (FStar.Universe.downgrade_val @u3 @u4 @x5 @x0))
       (FStar.Universe.downgrade_val @u3 @u4 @x5 @x1))
      (FStar.Universe.downgrade_val @u3 @u4 @x5 @x2)))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_2e0d7157fd4a3a2e08940e4ffd7da6ac @u3 @u4 @x5 @x6) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_2e0d7157fd4a3a2e08940e4ffd7da6ac))
  :named interpretation_Tm_abs_2e0d7157fd4a3a2e08940e4ffd7da6ac))


































; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__assoc @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__assoc@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc @u0 @x1 @x2))
    :qid @kick_partial_app_d8cd67fd19cc87d5b8106ceca682143a))
  :named @kick_partial_app_d8cd67fd19cc87d5b8106ceca682143a))
(declare-fun Tm_abs_baceb0d55c3423fa7bfdb76242283e2c (Universe Universe Term Term) Term)
; tot_fun_Tm_abs_baceb0d55c3423fa7bfdb76242283e2c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Universe.PCM.fst(33,28-33,89); use=FStar.Universe.PCM.fst(33,28-33,89)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (and
     (IsTotFun (Tm_abs_baceb0d55c3423fa7bfdb76242283e2c @u0 @u1 @x2 @x3))
     ;; def=FStar.Universe.PCM.fst(33,28-33,89); use=FStar.Universe.PCM.fst(33,28-33,89)
     (forall ((@x4 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_baceb0d55c3423fa7bfdb76242283e2c @u0 @u1 @x2 @x3) @x4))
       :pattern ((ApplyTT (Tm_abs_baceb0d55c3423fa7bfdb76242283e2c @u0 @u1 @x2 @x3) @x4))
       :qid tot_fun_Tm_abs_baceb0d55c3423fa7bfdb76242283e2c.1)))
    :pattern ((Tm_abs_baceb0d55c3423fa7bfdb76242283e2c @u0 @u1 @x2 @x3))
    :qid tot_fun_Tm_abs_baceb0d55c3423fa7bfdb76242283e2c))
  :named tot_fun_Tm_abs_baceb0d55c3423fa7bfdb76242283e2c))
; interpretation_Tm_abs_baceb0d55c3423fa7bfdb76242283e2c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Universe.PCM.fst(33,28-33,89); use=FStar.Universe.PCM.fst(33,28-33,89)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_baceb0d55c3423fa7bfdb76242283e2c @u3 @u4 @x5 @x6) @x0) @x1)
      @x2)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__assoc@tok @u3) @x5) @x6)
        (FStar.Universe.downgrade_val @u3 @u4 @x5 @x0))
       (FStar.Universe.downgrade_val @u3 @u4 @x5 @x1))
      (FStar.Universe.downgrade_val @u3 @u4 @x5 @x2)))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_baceb0d55c3423fa7bfdb76242283e2c @u3 @u4 @x5 @x6) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_baceb0d55c3423fa7bfdb76242283e2c))
  :named interpretation_Tm_abs_baceb0d55c3423fa7bfdb76242283e2c))












; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__comm @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__comm@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__comm @u0 @x1 @x2))
    :qid @kick_partial_app_3f9e2f827fa5a3a43f275b40b82605f2))
  :named @kick_partial_app_3f9e2f827fa5a3a43f275b40b82605f2))
(declare-fun Tm_abs_4881af01093f76a43a5adb376084fa02 (Universe Universe Term Term) Term)
; tot_fun_Tm_abs_4881af01093f76a43a5adb376084fa02
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Universe.PCM.fst(32,25-32,67); use=FStar.Universe.PCM.fst(32,25-32,67)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (IsTotFun (Tm_abs_4881af01093f76a43a5adb376084fa02 @u0 @u1 @x2 @x3))
    :pattern ((Tm_abs_4881af01093f76a43a5adb376084fa02 @u0 @u1 @x2 @x3))
    :qid tot_fun_Tm_abs_4881af01093f76a43a5adb376084fa02))
  :named tot_fun_Tm_abs_4881af01093f76a43a5adb376084fa02))
; interpretation_Tm_abs_4881af01093f76a43a5adb376084fa02
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Universe.PCM.fst(32,25-32,67); use=FStar.Universe.PCM.fst(32,25-32,67)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_4881af01093f76a43a5adb376084fa02 @u2 @u3 @x4 @x5) @x0) @x1)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__comm@tok @u2) @x4) @x5)
       (FStar.Universe.downgrade_val @u2 @u3 @x4 @x0))
      (FStar.Universe.downgrade_val @u2 @u3 @x4 @x1)))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_4881af01093f76a43a5adb376084fa02 @u2 @u3 @x4 @x5) @x0) @x1))
    :qid interpretation_Tm_abs_4881af01093f76a43a5adb376084fa02))
  :named interpretation_Tm_abs_4881af01093f76a43a5adb376084fa02))








































; Encoding query formula : forall (a: Type) (p: FStar.PCM.pcm a).
;   (* - Could not prove post-condition *)
;   forall (return_val: Type).
;     return_val == FStar.Universe.raise_t a ==>
;     (forall (return_val: Type).
;         return_val == FStar.Universe.raise_t a ==>
;         (forall (x: FStar.Universe.raise_t a) (y: FStar.Universe.raise_t a).
;             p.p.composable (FStar.Universe.downgrade_val x) (FStar.Universe.downgrade_val y) <==>
;             p.p.composable (FStar.Universe.downgrade_val y) (FStar.Universe.downgrade_val x)) /\
;         (forall (any_result: FStar.PCM.symrel (FStar.Universe.raise_t a)).
;             (fun x y ->
;                 p.p.composable (FStar.Universe.downgrade_val x) (FStar.Universe.downgrade_val y)) ==
;             any_result ==>
;             (forall (x: FStar.Universe.raise_t a)
;                 (y:
;                 FStar.Universe.raise_t a
;                   {p.p.composable (FStar.Universe.downgrade_val x) (FStar.Universe.downgrade_val y)})
;               .
;                 (* - Could not prove post-condition *)
;                 p.p.composable (FStar.Universe.downgrade_val x) (FStar.Universe.downgrade_val y)) /\
;             (forall (any_result:
;                 (
;                       x: FStar.Universe.raise_t a ->
;                       y:
;                         FStar.Universe.raise_t a
;                           { p.p.composable (FStar.Universe.downgrade_val x)
;                               (FStar.Universe.downgrade_val y) }
;                     -> FStar.Universe.raise_t a)).
;                 (fun x y ->
;                     FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val x)
;                           (FStar.Universe.downgrade_val y))) ==
;                 any_result ==>
;                 (forall (any_result: FStar.PCM.pcm' (FStar.Universe.raise_t a)).
;                     FStar.PCM.Mkpcm'
;                       (fun x y ->
;                           p.p.composable (FStar.Universe.downgrade_val x)
;                             (FStar.Universe.downgrade_val y))
;                       (fun x y ->
;                           FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val x)
;                                 (FStar.Universe.downgrade_val y)))
;                       (FStar.Universe.raise_val p.p.one) ==
;                     any_result ==>
;                     (forall (return_val: FStar.PCM.pcm' (FStar.Universe.raise_t a)).
;                         return_val ==
;                         FStar.PCM.Mkpcm'
;                           (fun x y ->
;                               p.p.composable (FStar.Universe.downgrade_val x)
;                                 (FStar.Universe.downgrade_val y))
;                           (fun x y ->
;                               FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val x)
;                                     (FStar.Universe.downgrade_val y)))
;                           (FStar.Universe.raise_val p.p.one) ==>
;                         FStar.PCM.Mkpcm'
;                           (fun x y ->
;                               p.p.composable (FStar.Universe.downgrade_val x)
;                                 (FStar.Universe.downgrade_val y))
;                           (fun x y ->
;                               FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val x)
;                                     (FStar.Universe.downgrade_val y)))
;                           (FStar.Universe.raise_val p.p.one) ==
;                         return_val ==>
;                         (forall (x: FStar.Universe.raise_t a).
;                             (* - Subtyping check failed\n  - Expected type Type got type Type *)
;                             forall (y: FStar.Universe.raise_t a) (return_val: Type).
;                               return_val == FStar.Universe.raise_t a ==>
;                               (forall (return_val: Type).
;                                   return_val == FStar.Universe.raise_t a ==>
;                                   (forall (x: FStar.Universe.raise_t a)
;                                       (y: FStar.Universe.raise_t a).
;                                       p.p.composable (FStar.Universe.downgrade_val x)
;                                         (FStar.Universe.downgrade_val y) <==>
;                                       p.p.composable (FStar.Universe.downgrade_val y)
;                                         (FStar.Universe.downgrade_val x)) /\
;                                   (forall (any_result: FStar.PCM.symrel (FStar.Universe.raise_t a)).
;                                       (fun x y ->
;                                           p.p.composable (FStar.Universe.downgrade_val x)
;                                             (FStar.Universe.downgrade_val y)) ==
;                                       any_result ==>
;                                       (forall (x: FStar.Universe.raise_t a)
;                                           (y:
;                                           FStar.Universe.raise_t a
;                                             { p.p.composable (FStar.Universe.downgrade_val x)
;                                                 (FStar.Universe.downgrade_val y) }).
;                                           (* - Could not prove post-condition *)
;                                           p.p.composable (FStar.Universe.downgrade_val x)
;                                             (FStar.Universe.downgrade_val y))))) /\
;                         (forall (x: FStar.Universe.raise_t a)
;                             (y:
;                             FStar.Universe.raise_t a
;                               { (FStar.PCM.Mkpcm'
;                                     (fun x y ->
;                                         p.p.composable (FStar.Universe.downgrade_val x)
;                                           (FStar.Universe.downgrade_val y))
;                                     (fun x y ->
;                                         FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                   x)
;                                               (FStar.Universe.downgrade_val y)))
;                                     (FStar.Universe.raise_val p.p.one))
;                                   .composable x
;                                   y }).
;                             (* - Could not prove post-condition *)
;                             forall (p: Prims.pure_post Prims.unit).
;                               (forall (pure_result: Prims.unit).
;                                   (FStar.PCM.Mkpcm'
;                                       (fun x y ->
;                                           p.p.composable (FStar.Universe.downgrade_val x)
;                                             (FStar.Universe.downgrade_val y))
;                                       (fun x y ->
;                                           FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                     x)
;                                                 (FStar.Universe.downgrade_val y)))
;                                       (FStar.Universe.raise_val p.p.one))
;                                     .op x
;                                     y ==
;                                   (FStar.PCM.Mkpcm'
;                                       (fun x y ->
;                                           p.p.composable (FStar.Universe.downgrade_val x)
;                                             (FStar.Universe.downgrade_val y))
;                                       (fun x y ->
;                                           FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                     x)
;                                                 (FStar.Universe.downgrade_val y)))
;                                       (FStar.Universe.raise_val p.p.one))
;                                     .op y
;                                     x ==>
;                                   p pure_result) ==>
;                               p.p.composable (FStar.Universe.downgrade_val x)
;                                 (FStar.Universe.downgrade_val y) /\
;                               (forall (return_val:
;                                   y: a{p.p.composable (FStar.Universe.downgrade_val x) y}).
;                                   return_val == FStar.Universe.downgrade_val y ==>
;                                   (forall (pure_result: Prims.unit).
;                                       p.p.op (FStar.Universe.downgrade_val x)
;                                         (FStar.Universe.downgrade_val y) ==
;                                       p.p.op (FStar.Universe.downgrade_val y)
;                                         (FStar.Universe.downgrade_val x) ==>
;                                       p pure_result))) /\
;                         (forall (any_result:
;                             FStar.PCM.lem_commutative (FStar.PCM.Mkpcm'
;                                   (fun x y ->
;                                       p.p.composable (FStar.Universe.downgrade_val x)
;                                         (FStar.Universe.downgrade_val y))
;                                   (fun x y ->
;                                       FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                 x)
;                                             (FStar.Universe.downgrade_val y)))
;                                   (FStar.Universe.raise_val p.p.one))).
;                             (fun x y ->
;                                 p.comm (FStar.Universe.downgrade_val x)
;                                   (FStar.Universe.downgrade_val y)) ==
;                             any_result ==>
;                             (forall (x: FStar.Universe.raise_t a) (y: FStar.Universe.raise_t a).
;                                 (* - Subtyping check failed\n  - Expected type Type got type Type *)
;                                 forall (z: FStar.Universe.raise_t a).
;                                   (forall (return_val: Type).
;                                       return_val == FStar.Universe.raise_t a ==>
;                                       (forall (return_val: Type).
;                                           return_val == FStar.Universe.raise_t a ==>
;                                           (forall (x: FStar.Universe.raise_t a)
;                                               (y: FStar.Universe.raise_t a).
;                                               p.p.composable (FStar.Universe.downgrade_val x)
;                                                 (FStar.Universe.downgrade_val y) <==>
;                                               p.p.composable (FStar.Universe.downgrade_val y)
;                                                 (FStar.Universe.downgrade_val x)) /\
;                                           (forall (any_result:
;                                               FStar.PCM.symrel (FStar.Universe.raise_t a)).
;                                               (fun x y ->
;                                                   p.p.composable (FStar.Universe.downgrade_val x)
;                                                     (FStar.Universe.downgrade_val y)) ==
;                                               any_result ==>
;                                               (forall (x: FStar.Universe.raise_t a)
;                                                   (y:
;                                                   FStar.Universe.raise_t a
;                                                     { p.p.composable (FStar.Universe.downgrade_val x
;                                                         )
;                                                         (FStar.Universe.downgrade_val y) }).
;                                                   (* - Could not prove post-condition *)
;                                                   p.p.composable (FStar.Universe.downgrade_val x)
;                                                     (FStar.Universe.downgrade_val y))))) /\
;                                   ((FStar.PCM.Mkpcm'
;                                         (fun x y ->
;                                             p.p.composable (FStar.Universe.downgrade_val x)
;                                               (FStar.Universe.downgrade_val y))
;                                         (fun x y ->
;                                             FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                       x)
;                                                   (FStar.Universe.downgrade_val y)))
;                                         (FStar.Universe.raise_val p.p.one))
;                                       .composable y
;                                       z ==>
;                                     (forall (return_val: Type).
;                                         return_val == FStar.Universe.raise_t a ==>
;                                         (forall (return_val: Type).
;                                             return_val == FStar.Universe.raise_t a ==>
;                                             (forall (x: FStar.Universe.raise_t a)
;                                                 (y: FStar.Universe.raise_t a).
;                                                 p.p.composable (FStar.Universe.downgrade_val x)
;                                                   (FStar.Universe.downgrade_val y) <==>
;                                                 p.p.composable (FStar.Universe.downgrade_val y)
;                                                   (FStar.Universe.downgrade_val x)) /\
;                                             (forall (any_result:
;                                                 FStar.PCM.symrel (FStar.Universe.raise_t a)).
;                                                 (fun x y ->
;                                                     p.p.composable (FStar.Universe.downgrade_val x)
;                                                       (FStar.Universe.downgrade_val y)) ==
;                                                 any_result ==>
;                                                 (forall (x: FStar.Universe.raise_t a)
;                                                     (y:
;                                                     FStar.Universe.raise_t a
;                                                       { p.p.composable (FStar.Universe.downgrade_val
;                                                               x)
;                                                           (FStar.Universe.downgrade_val y) }).
;                                                     (* - Could not prove post-condition *)
;                                                     p.p.composable (FStar.Universe.downgrade_val x)
;                                                       (FStar.Universe.downgrade_val y)) /\
;                                                 (forall (any_result:
;                                                     (
;                                                           x: FStar.Universe.raise_t a ->
;                                                           y:
;                                                             FStar.Universe.raise_t a
;                                                               { p.p.composable (FStar.Universe.downgrade_val
;                                                                       x)
;                                                                   (FStar.Universe.downgrade_val y) }
;                                                         -> FStar.Universe.raise_t a)).
;                                                     (fun x y ->
;                                                         FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                                   x)
;                                                               (FStar.Universe.downgrade_val y))) ==
;                                                     any_result ==>
;                                                     (forall (any_result:
;                                                         FStar.PCM.pcm' (FStar.Universe.raise_t a)).
;                                                         FStar.PCM.Mkpcm'
;                                                           (fun x y ->
;                                                               p.p.composable (FStar.Universe.downgrade_val
;                                                                     x)
;                                                                 (FStar.Universe.downgrade_val y))
;                                                           (fun x y ->
;                                                               FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                                         x)
;                                                                     (FStar.Universe.downgrade_val y)
;                                                                 ))
;                                                           (FStar.Universe.raise_val p.p.one) ==
;                                                         any_result ==>
;                                                         (forall (return_val:
;                                                             FStar.PCM.pcm' (FStar.Universe.raise_t a
;                                                               )).
;                                                             return_val ==
;                                                             FStar.PCM.Mkpcm'
;                                                               (fun x y ->
;                                                                   p.p.composable (FStar.Universe.downgrade_val
;                                                                         x)
;                                                                     (FStar.Universe.downgrade_val y)
;                                                               )
;                                                               (fun x y ->
;                                                                   FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                                             x)
;                                                                         (FStar.Universe.downgrade_val
;                                                                             y)))
;                                                               (FStar.Universe.raise_val p.p.one) ==>
;                                                             FStar.PCM.Mkpcm'
;                                                               (fun x y ->
;                                                                   p.p.composable (FStar.Universe.downgrade_val
;                                                                         x)
;                                                                     (FStar.Universe.downgrade_val y)
;                                                               )
;                                                               (fun x y ->
;                                                                   FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                                             x)
;                                                                         (FStar.Universe.downgrade_val
;                                                                             y)))
;                                                               (FStar.Universe.raise_val p.p.one) ==
;                                                             return_val ==>
;                                                             (forall (any_result:
;                                                                 FStar.PCM.symrel (FStar.Universe.raise_t
;                                                                       a)).
;                                                                 (forall (x:
;                                                                     FStar.Universe.raise_t a)
;                                                                     (y: FStar.Universe.raise_t a).
;                                                                     p.p.composable (FStar.Universe.downgrade_val
;                                                                           x)
;                                                                       (FStar.Universe.downgrade_val y
;                                                                         ) <==>
;                                                                     p.p.composable (FStar.Universe.downgrade_val
;                                                                           y)
;                                                                       (FStar.Universe.downgrade_val x
;                                                                         )) /\
;                                                                 (forall (any_result:
;                                                                     FStar.PCM.symrel (FStar.Universe.raise_t
;                                                                           a)).
;                                                                     (fun x y ->
;                                                                         p.p.composable (FStar.Universe.downgrade_val
;                                                                               x)
;                                                                           (FStar.Universe.downgrade_val
;                                                                               y)) ==
;                                                                     any_result ==>
;                                                                     (forall (x:
;                                                                         FStar.Universe.raise_t a)
;                                                                         (y:
;                                                                         FStar.Universe.raise_t a
;                                                                           { p.p.composable (FStar.Universe.downgrade_val
;                                                                                   x)
;                                                                               (FStar.Universe.downgrade_val
;                                                                                   y) }).
;                                                                         (* - Could not prove post-condition *)
;                                                                         p.p.composable (FStar.Universe.downgrade_val
;                                                                               x)
;                                                                           (FStar.Universe.downgrade_val
;                                                                               y)) /\
;                                                                     (forall (any_result:
;                                                                         (
;                                                                               x:
;                                                                                 FStar.Universe.raise_t
;                                                                                   a ->
;                                                                               y:
;                                                                                 FStar.Universe.raise_t
;                                                                                   a
;                                                                                   { p.p.composable (FStar.Universe.downgrade_val
;                                                                                           x)
;                                                                                       (FStar.Universe.downgrade_val
;                                                                                           y) }
;                                                                             -> FStar.Universe.raise_t
;                                                                                 a)).
;                                                                         (fun x y ->
;                                                                             FStar.Universe.raise_val
;                                                                               (p.p.op (FStar.Universe.downgrade_val
;                                                                                       x)
;                                                                                   (FStar.Universe.downgrade_val
;                                                                                       y))) ==
;                                                                         any_result ==>
;                                                                         (forall (any_result:
;                                                                             FStar.PCM.pcm' (FStar.Universe.raise_t
;                                                                                   a)).
;                                                                             FStar.PCM.Mkpcm'
;                                                                               (fun x y ->
;                                                                                   p.p.composable (FStar.Universe.downgrade_val
;                                                                                         x)
;                                                                                     (FStar.Universe.downgrade_val
;                                                                                         y))
;                                                                               (fun x y ->
;                                                                                   FStar.Universe.raise_val
;                                                                                     (p.p.op (FStar.Universe.downgrade_val
;                                                                                             x)
;                                                                                         (FStar.Universe.downgrade_val
;                                                                                             y)))
;                                                                               (FStar.Universe.raise_val
;                                                                                   p.p.one) ==
;                                                                             any_result ==>
;                                                                             (FStar.PCM.Mkpcm'
;                                                                                 (fun x y ->
;                                                                                     p.p.composable (FStar.Universe.downgrade_val
;                                                                                           x)
;                                                                                       (FStar.Universe.downgrade_val
;                                                                                           y))
;                                                                                 (fun x y ->
;                                                                                     FStar.Universe.raise_val
;                                                                                       (p.p.op (FStar.Universe.downgrade_val
;                                                                                               x)
;                                                                                           (FStar.Universe.downgrade_val
;                                                                                               y)))
;                                                                                 (FStar.Universe.raise_val
;                                                                                     p.p.one))
;                                                                               .composable y
;                                                                               z)))))))))))) /\
;                             (forall (x: FStar.Universe.raise_t a)
;                                 (y: FStar.Universe.raise_t a)
;                                 (z:
;                                 FStar.Universe.raise_t a
;                                   { (FStar.PCM.Mkpcm'
;                                         (fun x y ->
;                                             p.p.composable (FStar.Universe.downgrade_val x)
;                                               (FStar.Universe.downgrade_val y))
;                                         (fun x y ->
;                                             FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                       x)
;                                                   (FStar.Universe.downgrade_val y)))
;                                         (FStar.Universe.raise_val p.p.one))
;                                       .composable y
;                                       z /\
;                                     (FStar.PCM.Mkpcm'
;                                         (fun x y ->
;                                             p.p.composable (FStar.Universe.downgrade_val x)
;                                               (FStar.Universe.downgrade_val y))
;                                         (fun x y ->
;                                             FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                       x)
;                                                   (FStar.Universe.downgrade_val y)))
;                                         (FStar.Universe.raise_val p.p.one))
;                                       .composable x
;                                       ((FStar.PCM.Mkpcm'
;                                             (fun x y ->
;                                                 p.p.composable (FStar.Universe.downgrade_val x)
;                                                   (FStar.Universe.downgrade_val y))
;                                             (fun x y ->
;                                                 FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                           x)
;                                                       (FStar.Universe.downgrade_val y)))
;                                             (FStar.Universe.raise_val p.p.one))
;                                           .op y
;                                           z) }).
;                                 (* - Could not prove post-condition *)
;                                 forall (p: Prims.pure_post Prims.unit).
;                                   (forall (pure_result: Prims.unit).
;                                       (FStar.PCM.Mkpcm'
;                                           (fun x y ->
;                                               p.p.composable (FStar.Universe.downgrade_val x)
;                                                 (FStar.Universe.downgrade_val y))
;                                           (fun x y ->
;                                               FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                         x)
;                                                     (FStar.Universe.downgrade_val y)))
;                                           (FStar.Universe.raise_val p.p.one))
;                                         .composable x
;                                         y /\
;                                       (FStar.PCM.Mkpcm'
;                                           (fun x y ->
;                                               p.p.composable (FStar.Universe.downgrade_val x)
;                                                 (FStar.Universe.downgrade_val y))
;                                           (fun x y ->
;                                               FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                         x)
;                                                     (FStar.Universe.downgrade_val y)))
;                                           (FStar.Universe.raise_val p.p.one))
;                                         .composable ((FStar.PCM.Mkpcm'
;                                               (fun x y ->
;                                                   p.p.composable (FStar.Universe.downgrade_val x)
;                                                     (FStar.Universe.downgrade_val y))
;                                               (fun x y ->
;                                                   FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                             x)
;                                                         (FStar.Universe.downgrade_val y)))
;                                               (FStar.Universe.raise_val p.p.one))
;                                             .op x
;                                             y)
;                                         z /\
;                                       (FStar.PCM.Mkpcm'
;                                           (fun x y ->
;                                               p.p.composable (FStar.Universe.downgrade_val x)
;                                                 (FStar.Universe.downgrade_val y))
;                                           (fun x y ->
;                                               FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                         x)
;                                                     (FStar.Universe.downgrade_val y)))
;                                           (FStar.Universe.raise_val p.p.one))
;                                         .op x
;                                         ((FStar.PCM.Mkpcm'
;                                               (fun x y ->
;                                                   p.p.composable (FStar.Universe.downgrade_val x)
;                                                     (FStar.Universe.downgrade_val y))
;                                               (fun x y ->
;                                                   FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                             x)
;                                                         (FStar.Universe.downgrade_val y)))
;                                               (FStar.Universe.raise_val p.p.one))
;                                             .op y
;                                             z) ==
;                                       (FStar.PCM.Mkpcm'
;                                           (fun x y ->
;                                               p.p.composable (FStar.Universe.downgrade_val x)
;                                                 (FStar.Universe.downgrade_val y))
;                                           (fun x y ->
;                                               FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                         x)
;                                                     (FStar.Universe.downgrade_val y)))
;                                           (FStar.Universe.raise_val p.p.one))
;                                         .op ((FStar.PCM.Mkpcm'
;                                               (fun x y ->
;                                                   p.p.composable (FStar.Universe.downgrade_val x)
;                                                     (FStar.Universe.downgrade_val y))
;                                               (fun x y ->
;                                                   FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                             x)
;                                                         (FStar.Universe.downgrade_val y)))
;                                               (FStar.Universe.raise_val p.p.one))
;                                             .op x
;                                             y)
;                                         z ==>
;                                       p pure_result) ==>
;                                   p.p.composable (FStar.Universe.downgrade_val y)
;                                     (FStar.Universe.downgrade_val z) /\
;                                   p.p.composable (FStar.Universe.downgrade_val x)
;                                     (p.p.op (FStar.Universe.downgrade_val y)
;                                         (FStar.Universe.downgrade_val z)) /\
;                                   (forall (return_val:
;                                       z:
;                                       a
;                                         { p.p.composable (FStar.Universe.downgrade_val y) z /\
;                                           p.p.composable (FStar.Universe.downgrade_val x)
;                                             (p.p.op (FStar.Universe.downgrade_val y) z) }).
;                                       return_val == FStar.Universe.downgrade_val z ==>
;                                       (forall (pure_result: Prims.unit).
;                                           p.p.composable (FStar.Universe.downgrade_val x)
;                                             (FStar.Universe.downgrade_val y) /\
;                                           p.p.composable (p.p.op (FStar.Universe.downgrade_val x)
;                                                 (FStar.Universe.downgrade_val y))
;                                             (FStar.Universe.downgrade_val z) /\
;                                           p.p.op (FStar.Universe.downgrade_val x)
;                                             (p.p.op (FStar.Universe.downgrade_val y)
;                                                 (FStar.Universe.downgrade_val z)) ==
;                                           p.p.op (p.p.op (FStar.Universe.downgrade_val x)
;                                                 (FStar.Universe.downgrade_val y))
;                                             (FStar.Universe.downgrade_val z) ==>
;                                           p pure_result))) /\
;                             (forall (any_result:
;                                 FStar.PCM.lem_assoc_l (FStar.PCM.Mkpcm'
;                                       (fun x y ->
;                                           p.p.composable (FStar.Universe.downgrade_val x)
;                                             (FStar.Universe.downgrade_val y))
;                                       (fun x y ->
;                                           FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                     x)
;                                                 (FStar.Universe.downgrade_val y)))
;                                       (FStar.Universe.raise_val p.p.one))).
;                                 (fun x y z ->
;                                     p.assoc (FStar.Universe.downgrade_val x)
;                                       (FStar.Universe.downgrade_val y)
;                                       (FStar.Universe.downgrade_val z)) ==
;                                 any_result ==>
;                                 (forall (x: FStar.Universe.raise_t a) (y: FStar.Universe.raise_t a).
;                                     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;                                     forall (z: FStar.Universe.raise_t a).
;                                       (forall (return_val: Type).
;                                           return_val == FStar.Universe.raise_t a ==>
;                                           (forall (return_val: Type).
;                                               return_val == FStar.Universe.raise_t a ==>
;                                               (forall (x: FStar.Universe.raise_t a)
;                                                   (y: FStar.Universe.raise_t a).
;                                                   p.p.composable (FStar.Universe.downgrade_val x)
;                                                     (FStar.Universe.downgrade_val y) <==>
;                                                   p.p.composable (FStar.Universe.downgrade_val y)
;                                                     (FStar.Universe.downgrade_val x)) /\
;                                               (forall (any_result:
;                                                   FStar.PCM.symrel (FStar.Universe.raise_t a)).
;                                                   (fun x y ->
;                                                       p.p.composable (FStar.Universe.downgrade_val x
;                                                         )
;                                                         (FStar.Universe.downgrade_val y)) ==
;                                                   any_result ==>
;                                                   (forall (x: FStar.Universe.raise_t a)
;                                                       (y:
;                                                       FStar.Universe.raise_t a
;                                                         { p.p.composable (FStar.Universe.downgrade_val
;                                                                 x)
;                                                             (FStar.Universe.downgrade_val y) }).
;                                                       (* - Could not prove post-condition *)
;                                                       p.p.composable (FStar.Universe.downgrade_val x
;                                                         )
;                                                         (FStar.Universe.downgrade_val y))))) /\
;                                       ((FStar.PCM.Mkpcm'
;                                             (fun x y ->
;                                                 p.p.composable (FStar.Universe.downgrade_val x)
;                                                   (FStar.Universe.downgrade_val y))
;                                             (fun x y ->
;                                                 FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                           x)
;                                                       (FStar.Universe.downgrade_val y)))
;                                             (FStar.Universe.raise_val p.p.one))
;                                           .composable x
;                                           y ==>
;                                         (forall (return_val: Type).
;                                             return_val == FStar.Universe.raise_t a ==>
;                                             (forall (return_val: Type).
;                                                 return_val == FStar.Universe.raise_t a ==>
;                                                 (forall (x: FStar.Universe.raise_t a)
;                                                     (y: FStar.Universe.raise_t a).
;                                                     p.p.composable (FStar.Universe.downgrade_val x)
;                                                       (FStar.Universe.downgrade_val y) <==>
;                                                     p.p.composable (FStar.Universe.downgrade_val y)
;                                                       (FStar.Universe.downgrade_val x)) /\
;                                                 (forall (any_result:
;                                                     FStar.PCM.symrel (FStar.Universe.raise_t a)).
;                                                     (fun x y ->
;                                                         p.p.composable (FStar.Universe.downgrade_val
;                                                               x)
;                                                           (FStar.Universe.downgrade_val y)) ==
;                                                     any_result ==>
;                                                     (forall (x: FStar.Universe.raise_t a)
;                                                         (y:
;                                                         FStar.Universe.raise_t a
;                                                           { p.p.composable (FStar.Universe.downgrade_val
;                                                                   x)
;                                                               (FStar.Universe.downgrade_val y) }).
;                                                         (* - Could not prove post-condition *)
;                                                         p.p.composable (FStar.Universe.downgrade_val
;                                                               x)
;                                                           (FStar.Universe.downgrade_val y)) /\
;                                                     (forall (any_result:
;                                                         (
;                                                               x: FStar.Universe.raise_t a ->
;                                                               y:
;                                                                 FStar.Universe.raise_t a
;                                                                   { p.p.composable (FStar.Universe.downgrade_val
;                                                                           x)
;                                                                       (FStar.Universe.downgrade_val y
;                                                                         ) }
;                                                             -> FStar.Universe.raise_t a)).
;                                                         (fun x y ->
;                                                             FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                                       x)
;                                                                   (FStar.Universe.downgrade_val y))) ==
;                                                         any_result ==>
;                                                         (forall (any_result:
;                                                             FStar.PCM.pcm' (FStar.Universe.raise_t a
;                                                               )).
;                                                             FStar.PCM.Mkpcm'
;                                                               (fun x y ->
;                                                                   p.p.composable (FStar.Universe.downgrade_val
;                                                                         x)
;                                                                     (FStar.Universe.downgrade_val y)
;                                                               )
;                                                               (fun x y ->
;                                                                   FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                                             x)
;                                                                         (FStar.Universe.downgrade_val
;                                                                             y)))
;                                                               (FStar.Universe.raise_val p.p.one) ==
;                                                             any_result ==>
;                                                             (forall (return_val:
;                                                                 FStar.PCM.pcm' (FStar.Universe.raise_t
;                                                                       a)).
;                                                                 return_val ==
;                                                                 FStar.PCM.Mkpcm'
;                                                                   (fun x y ->
;                                                                       p.p.composable (FStar.Universe.downgrade_val
;                                                                             x)
;                                                                         (FStar.Universe.downgrade_val
;                                                                             y))
;                                                                   (fun x y ->
;                                                                       FStar.Universe.raise_val (p.p
;                                                                             .op (FStar.Universe.downgrade_val
;                                                                                 x)
;                                                                             (FStar.Universe.downgrade_val
;                                                                                 y)))
;                                                                   (FStar.Universe.raise_val p.p.one) ==>
;                                                                 FStar.PCM.Mkpcm'
;                                                                   (fun x y ->
;                                                                       p.p.composable (FStar.Universe.downgrade_val
;                                                                             x)
;                                                                         (FStar.Universe.downgrade_val
;                                                                             y))
;                                                                   (fun x y ->
;                                                                       FStar.Universe.raise_val (p.p
;                                                                             .op (FStar.Universe.downgrade_val
;                                                                                 x)
;                                                                             (FStar.Universe.downgrade_val
;                                                                                 y)))
;                                                                   (FStar.Universe.raise_val p.p.one) ==
;                                                                 return_val ==>
;                                                                 (forall (any_result:
;                                                                     FStar.PCM.symrel (FStar.Universe.raise_t
;                                                                           a)).
;                                                                     (forall (x:
;                                                                         FStar.Universe.raise_t a)
;                                                                         (y:
;                                                                         FStar.Universe.raise_t a).
;                                                                         p.p.composable (FStar.Universe.downgrade_val
;                                                                               x)
;                                                                           (FStar.Universe.downgrade_val
;                                                                               y) <==>
;                                                                         p.p.composable (FStar.Universe.downgrade_val
;                                                                               y)
;                                                                           (FStar.Universe.downgrade_val
;                                                                               x)) /\
;                                                                     (forall (any_result:
;                                                                         FStar.PCM.symrel (FStar.Universe.raise_t
;                                                                               a)).
;                                                                         (fun x y ->
;                                                                             p.p.composable (FStar.Universe.downgrade_val
;                                                                                   x)
;                                                                               (FStar.Universe.downgrade_val
;                                                                                   y)) ==
;                                                                         any_result ==>
;                                                                         (forall (x:
;                                                                             FStar.Universe.raise_t a)
;                                                                             (y:
;                                                                             FStar.Universe.raise_t a
;                                                                               { p.p.composable (FStar.Universe.downgrade_val
;                                                                                       x)
;                                                                                   (FStar.Universe.downgrade_val
;                                                                                       y) }).
;                                                                             (* - Could not prove post-condition *)
;                                                                             p.p.composable (FStar.Universe.downgrade_val
;                                                                                   x)
;                                                                               (FStar.Universe.downgrade_val
;                                                                                   y)) /\
;                                                                         (forall (any_result:
;                                                                             (
;                                                                                   x:
;                                                                                     FStar.Universe.raise_t
;                                                                                       a ->
;                                                                                   y:
;                                                                                     FStar.Universe.raise_t
;                                                                                       a
;                                                                                       { p.p
;                                                                                           .composable
;                                                                                           (FStar.Universe.downgrade_val
;                                                                                               x)
;                                                                                           (FStar.Universe.downgrade_val
;                                                                                               y) }
;                                                                                 -> FStar.Universe.raise_t
;                                                                                     a)).
;                                                                             (fun x y ->
;                                                                                 FStar.Universe.raise_val
;                                                                                   (p.p.op (FStar.Universe.downgrade_val
;                                                                                           x)
;                                                                                       (FStar.Universe.downgrade_val
;                                                                                           y))) ==
;                                                                             any_result ==>
;                                                                             (forall (any_result:
;                                                                                 FStar.PCM.pcm' (FStar.Universe.raise_t
;                                                                                       a)).
;                                                                                 FStar.PCM.Mkpcm'
;                                                                                   (fun x y ->
;                                                                                       p.p.composable
;                                                                                         (FStar.Universe.downgrade_val
;                                                                                             x)
;                                                                                         (FStar.Universe.downgrade_val
;                                                                                             y))
;                                                                                   (fun x y ->
;                                                                                       FStar.Universe.raise_val
;                                                                                         (p.p.op (FStar.Universe.downgrade_val
;                                                                                                 x)
;                                                                                             (FStar.Universe.downgrade_val
;                                                                                                 y)))
;                                                                                   (FStar.Universe.raise_val
;                                                                                       p.p.one) ==
;                                                                                 any_result ==>
;                                                                                 (FStar.PCM.Mkpcm'
;                                                                                     (fun x y ->
;                                                                                         p.p
;                                                                                           .composable
;                                                                                           (FStar.Universe.downgrade_val
;                                                                                               x)
;                                                                                           (FStar.Universe.downgrade_val
;                                                                                               y))
;                                                                                     (fun x y ->
;                                                                                         FStar.Universe.raise_val
;                                                                                           (p.p.op (FStar.Universe.downgrade_val
;                                                                                                   x)
;                                                                                               (FStar.Universe.downgrade_val
;                                                                                                   y)
;                                                                                           ))
;                                                                                     (FStar.Universe.raise_val
;                                                                                         p.p.one))
;                                                                                   .composable x
;                                                                                   y)))))))))))) /\
;                                 (forall (x: FStar.Universe.raise_t a)
;                                     (y: FStar.Universe.raise_t a)
;                                     (z:
;                                     FStar.Universe.raise_t a
;                                       { (FStar.PCM.Mkpcm'
;                                             (fun x y ->
;                                                 p.p.composable (FStar.Universe.downgrade_val x)
;                                                   (FStar.Universe.downgrade_val y))
;                                             (fun x y ->
;                                                 FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                           x)
;                                                       (FStar.Universe.downgrade_val y)))
;                                             (FStar.Universe.raise_val p.p.one))
;                                           .composable x
;                                           y /\
;                                         (FStar.PCM.Mkpcm'
;                                             (fun x y ->
;                                                 p.p.composable (FStar.Universe.downgrade_val x)
;                                                   (FStar.Universe.downgrade_val y))
;                                             (fun x y ->
;                                                 FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                           x)
;                                                       (FStar.Universe.downgrade_val y)))
;                                             (FStar.Universe.raise_val p.p.one))
;                                           .composable ((FStar.PCM.Mkpcm'
;                                                 (fun x y ->
;                                                     p.p.composable (FStar.Universe.downgrade_val x)
;                                                       (FStar.Universe.downgrade_val y))
;                                                 (fun x y ->
;                                                     FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                               x)
;                                                           (FStar.Universe.downgrade_val y)))
;                                                 (FStar.Universe.raise_val p.p.one))
;                                               .op x
;                                               y)
;                                           z }).
;                                     (* - Could not prove post-condition *)
;                                     forall (p: Prims.pure_post Prims.unit).
;                                       (forall (pure_result: Prims.unit).
;                                           (FStar.PCM.Mkpcm'
;                                               (fun x y ->
;                                                   p.p.composable (FStar.Universe.downgrade_val x)
;                                                     (FStar.Universe.downgrade_val y))
;                                               (fun x y ->
;                                                   FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                             x)
;                                                         (FStar.Universe.downgrade_val y)))
;                                               (FStar.Universe.raise_val p.p.one))
;                                             .composable y
;                                             z /\
;                                           (FStar.PCM.Mkpcm'
;                                               (fun x y ->
;                                                   p.p.composable (FStar.Universe.downgrade_val x)
;                                                     (FStar.Universe.downgrade_val y))
;                                               (fun x y ->
;                                                   FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                             x)
;                                                         (FStar.Universe.downgrade_val y)))
;                                               (FStar.Universe.raise_val p.p.one))
;                                             .composable x
;                                             ((FStar.PCM.Mkpcm'
;                                                   (fun x y ->
;                                                       p.p.composable (FStar.Universe.downgrade_val x
;                                                         )
;                                                         (FStar.Universe.downgrade_val y))
;                                                   (fun x y ->
;                                                       FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                                 x)
;                                                             (FStar.Universe.downgrade_val y)))
;                                                   (FStar.Universe.raise_val p.p.one))
;                                                 .op y
;                                                 z) /\
;                                           (FStar.PCM.Mkpcm'
;                                               (fun x y ->
;                                                   p.p.composable (FStar.Universe.downgrade_val x)
;                                                     (FStar.Universe.downgrade_val y))
;                                               (fun x y ->
;                                                   FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                             x)
;                                                         (FStar.Universe.downgrade_val y)))
;                                               (FStar.Universe.raise_val p.p.one))
;                                             .op x
;                                             ((FStar.PCM.Mkpcm'
;                                                   (fun x y ->
;                                                       p.p.composable (FStar.Universe.downgrade_val x
;                                                         )
;                                                         (FStar.Universe.downgrade_val y))
;                                                   (fun x y ->
;                                                       FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                                 x)
;                                                             (FStar.Universe.downgrade_val y)))
;                                                   (FStar.Universe.raise_val p.p.one))
;                                                 .op y
;                                                 z) ==
;                                           (FStar.PCM.Mkpcm'
;                                               (fun x y ->
;                                                   p.p.composable (FStar.Universe.downgrade_val x)
;                                                     (FStar.Universe.downgrade_val y))
;                                               (fun x y ->
;                                                   FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                             x)
;                                                         (FStar.Universe.downgrade_val y)))
;                                               (FStar.Universe.raise_val p.p.one))
;                                             .op ((FStar.PCM.Mkpcm'
;                                                   (fun x y ->
;                                                       p.p.composable (FStar.Universe.downgrade_val x
;                                                         )
;                                                         (FStar.Universe.downgrade_val y))
;                                                   (fun x y ->
;                                                       FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                                 x)
;                                                             (FStar.Universe.downgrade_val y)))
;                                                   (FStar.Universe.raise_val p.p.one))
;                                                 .op x
;                                                 y)
;                                             z ==>
;                                           p pure_result) ==>
;                                       p.p.composable (FStar.Universe.downgrade_val x)
;                                         (FStar.Universe.downgrade_val y) /\
;                                       p.p.composable (p.p.op (FStar.Universe.downgrade_val x)
;                                             (FStar.Universe.downgrade_val y))
;                                         (FStar.Universe.downgrade_val z) /\
;                                       (forall (return_val:
;                                           z:
;                                           a
;                                             { p.p.composable (FStar.Universe.downgrade_val x)
;                                                 (FStar.Universe.downgrade_val y) /\
;                                               p.p.composable (p.p.op (FStar.Universe.downgrade_val x
;                                                     )
;                                                     (FStar.Universe.downgrade_val y))
;                                                 z }).
;                                           return_val == FStar.Universe.downgrade_val z ==>
;                                           (forall (pure_result: Prims.unit).
;                                               p.p.composable (FStar.Universe.downgrade_val y)
;                                                 (FStar.Universe.downgrade_val z) /\
;                                               p.p.composable (FStar.Universe.downgrade_val x)
;                                                 (p.p.op (FStar.Universe.downgrade_val y)
;                                                     (FStar.Universe.downgrade_val z)) /\
;                                               p.p.op (FStar.Universe.downgrade_val x)
;                                                 (p.p.op (FStar.Universe.downgrade_val y)
;                                                     (FStar.Universe.downgrade_val z)) ==
;                                               p.p.op (p.p.op (FStar.Universe.downgrade_val x)
;                                                     (FStar.Universe.downgrade_val y))
;                                                 (FStar.Universe.downgrade_val z) ==>
;                                               p pure_result))) /\
;                                 (forall (any_result:
;                                     FStar.PCM.lem_assoc_r (FStar.PCM.Mkpcm'
;                                           (fun x y ->
;                                               p.p.composable (FStar.Universe.downgrade_val x)
;                                                 (FStar.Universe.downgrade_val y))
;                                           (fun x y ->
;                                               FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                         x)
;                                                     (FStar.Universe.downgrade_val y)))
;                                           (FStar.Universe.raise_val p.p.one))).
;                                     (fun x y z ->
;                                         p.assoc_r (FStar.Universe.downgrade_val x)
;                                           (FStar.Universe.downgrade_val y)
;                                           (FStar.Universe.downgrade_val z)) ==
;                                     any_result ==>
;                                     (forall (x: FStar.Universe.raise_t a).
;                                         (* - Could not prove post-condition *)
;                                         forall (p: Prims.pure_post Prims.unit).
;                                           (forall (pure_result: Prims.unit).
;                                               (FStar.PCM.Mkpcm'
;                                                   (fun x y ->
;                                                       p.p.composable (FStar.Universe.downgrade_val x
;                                                         )
;                                                         (FStar.Universe.downgrade_val y))
;                                                   (fun x y ->
;                                                       FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                                 x)
;                                                             (FStar.Universe.downgrade_val y)))
;                                                   (FStar.Universe.raise_val p.p.one))
;                                                 .composable x
;                                                 (FStar.PCM.Mkpcm'
;                                                     (fun x y ->
;                                                         p.p.composable (FStar.Universe.downgrade_val
;                                                               x)
;                                                           (FStar.Universe.downgrade_val y))
;                                                     (fun x y ->
;                                                         FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                                   x)
;                                                               (FStar.Universe.downgrade_val y)))
;                                                     (FStar.Universe.raise_val p.p.one))
;                                                   .one /\
;                                               (FStar.PCM.Mkpcm'
;                                                   (fun x y ->
;                                                       p.p.composable (FStar.Universe.downgrade_val x
;                                                         )
;                                                         (FStar.Universe.downgrade_val y))
;                                                   (fun x y ->
;                                                       FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                                 x)
;                                                             (FStar.Universe.downgrade_val y)))
;                                                   (FStar.Universe.raise_val p.p.one))
;                                                 .op x
;                                                 (FStar.PCM.Mkpcm'
;                                                     (fun x y ->
;                                                         p.p.composable (FStar.Universe.downgrade_val
;                                                               x)
;                                                           (FStar.Universe.downgrade_val y))
;                                                     (fun x y ->
;                                                         FStar.Universe.raise_val (p.p.op (FStar.Universe.downgrade_val
;                                                                   x)
;                                                               (FStar.Universe.downgrade_val y)))
;                                                     (FStar.Universe.raise_val p.p.one))
;                                                   .one ==
;                                               x ==>
;                                               p pure_result) ==>
;                                           (forall (pure_result: Prims.unit).
;                                               p.p.composable (FStar.Universe.downgrade_val x)
;                                                 p.p.one /\
;                                               p.p.op (FStar.Universe.downgrade_val x) p.p.one ==
;                                               FStar.Universe.downgrade_val x ==>
;                                               p pure_result))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let raise’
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
      (and (HasType @x0 (Tm_type a)) (HasType @x1 (FStar.PCM.pcm a @x0)))
      ;; def=Prims.fst(322,2-322,58); use=FStar.Universe.PCM.fst(27,6-36,53)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type (U_max a b)))
          ;; def=Prims.fst(322,26-322,41); use=FStar.Universe.PCM.fst(27,6-36,53)
          (= @x2 (FStar.Universe.raise_t a b @x0)))
         ;; def=Prims.fst(322,2-322,58); use=FStar.Universe.PCM.fst(27,6-36,53)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (Tm_type (U_max a b)))
             ;; def=Prims.fst(322,26-322,41); use=FStar.Universe.PCM.fst(27,6-36,53)
             (= @x3 (FStar.Universe.raise_t a b @x0)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Universe.PCM.fst(27,6-36,53)
            (and
             ;; def=FStar.PCM.fst(24,48-24,78); use=FStar.Universe.PCM.fst(28,38-28,88)
             (forall ((@x4 Term) (@x5 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.Universe.raise_t a b @x0))
                 (HasType @x5 (FStar.Universe.raise_t a b @x0)))
                ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.Universe.PCM.fst(28,38-28,88)
                (or
                 label_1
                 ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.Universe.PCM.fst(28,38-28,88)
                 (iff
                  ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(28,38-28,88)
                  (Valid
                   ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(28,38-28,88)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok a) @x0)
                      (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                     (FStar.Universe.downgrade_val a b @x0 @x4))
                    (FStar.Universe.downgrade_val a b @x0 @x5)))
                  ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(28,38-28,88)
                  (Valid
                   ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(28,38-28,88)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok a) @x0)
                      (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                     (FStar.Universe.downgrade_val a b @x0 @x5))
                    (FStar.Universe.downgrade_val a b @x0 @x4))))))
               :qid @query.3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(27,6-36,53)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.PCM.symrel (U_max a b) (FStar.Universe.raise_t a b @x0)))
                 ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.Universe.PCM.fst(27,6-36,53)
                 (= (Tm_abs_7c0765b772565feca45f0a55f435abb3 a b @x0 @x1) @x4))
                ;; def=Prims.fst(427,77-427,89); use=FStar.Universe.PCM.fst(27,6-36,53)
                (and
                 ;; def=FStar.Universe.PCM.fst(27,6-36,53); use=FStar.Universe.PCM.fst(27,6-36,53)
                 (forall ((@x5 Term) (@x6 Term))
                  (! (implies
                    (and
                     (HasType @x5 (FStar.Universe.raise_t a b @x0))
                     (HasType @x6 (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a a b @x0 @x1 @x5)))
                    ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(29,66-29,83)
                    (or
                     label_2
                     ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(29,66-29,83)
                     (Valid
                      ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(29,66-29,83)
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok a) @x0)
                         (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                        (FStar.Universe.downgrade_val a b @x0 @x5))
                       (FStar.Universe.downgrade_val a b @x0 @x6)))))
                   :qid @query.5))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(27,6-36,53)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 (Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97 a b @x0 @x1))
                     ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.Universe.PCM.fst(27,6-36,53)
                     (= (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 a b @x0 @x1) @x5))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(27,6-36,53)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 (FStar.PCM.pcm_ (U_max a b) (FStar.Universe.raise_t a b @x0)))
                        ;; def=FStar.PCM.fst(70,4-70,10); use=FStar.Universe.PCM.fst(27,6-36,53)
                        (=
                         (FStar.PCM.Mkpcm_
                          (U_max a b)
                          (FStar.Universe.raise_t a b @x0)
                          (Tm_abs_7c0765b772565feca45f0a55f435abb3 a b @x0 @x1)
                          (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 a b @x0 @x1)
                          (FStar.Universe.raise_val
                           a
                           b
                           @x0
                           (FStar.PCM.__proj__Mkpcm___item__one
                            a
                            @x0
                            (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))))
                         @x6))
                       ;; def=Prims.fst(322,2-322,58); use=FStar.Universe.PCM.fst(27,6-36,53)
                       (forall ((@x7 Term))
                        (! (implies
                          (and
                           (HasType
                            @x7
                            (FStar.PCM.pcm_ (U_max a b) (FStar.Universe.raise_t a b @x0)))
                           ;; def=Prims.fst(322,26-322,41); use=FStar.Universe.PCM.fst(27,6-36,53)
                           (=
                            @x7
                            (FStar.PCM.Mkpcm_
                             (U_max a b)
                             (FStar.Universe.raise_t a b @x0)
                             (Tm_abs_7c0765b772565feca45f0a55f435abb3 a b @x0 @x1)
                             (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 a b @x0 @x1)
                             (FStar.Universe.raise_val
                              a
                              b
                              @x0
                              (FStar.PCM.__proj__Mkpcm___item__one
                               a
                               @x0
                               (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))))
                           ;; def=FStar.PCM.fst(70,2-70,3); use=FStar.Universe.PCM.fst(27,6-36,53)
                           (=
                            (FStar.PCM.Mkpcm_
                             (U_max a b)
                             (FStar.Universe.raise_t a b @x0)
                             (Tm_abs_7c0765b772565feca45f0a55f435abb3 a b @x0 @x1)
                             (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 a b @x0 @x1)
                             (FStar.Universe.raise_val
                              a
                              b
                              @x0
                              (FStar.PCM.__proj__Mkpcm___item__one
                               a
                               @x0
                               (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))))
                            @x7))
                          ;; def=Prims.fst(427,77-427,89); use=FStar.Universe.PCM.fst(27,6-36,53)
                          (and
                           ;; def=FStar.Universe.PCM.fst(27,6-36,53); use=FStar.Universe.PCM.fst(27,6-36,53)
                           (forall ((@x8 Term))
                            (! (implies
                              (HasType @x8 (FStar.Universe.raise_t a b @x0))
                              ;; def=FStar.Universe.PCM.fst(32,25-32,67); use=FStar.Universe.PCM.fst(32,25-32,67)
                              (forall ((@x9 Term) (@x10 Term))
                               (! (implies
                                 (and
                                  (HasType @x9 (FStar.Universe.raise_t a b @x0))
                                  (HasType @x10 (Tm_type (U_max a b)))
                                  ;; def=Prims.fst(322,26-322,41); use=FStar.Universe.PCM.fst(32,25-32,67)
                                  (= @x10 (FStar.Universe.raise_t a b @x0)))
                                 ;; def=Prims.fst(322,2-322,58); use=FStar.Universe.PCM.fst(32,25-32,67)
                                 (forall ((@x11 Term))
                                  (! (implies
                                    (and
                                     (HasType @x11 (Tm_type (U_max a b)))
                                     ;; def=Prims.fst(322,26-322,41); use=FStar.Universe.PCM.fst(32,25-32,67)
                                     (= @x11 (FStar.Universe.raise_t a b @x0)))
                                    ;; def=Prims.fst(427,77-427,89); use=FStar.Universe.PCM.fst(32,25-32,67)
                                    (and
                                     ;; def=FStar.PCM.fst(24,48-24,78); use=FStar.Universe.PCM.fst(32,25-32,67)
                                     (forall ((@x12 Term) (@x13 Term))
                                      (! (implies
                                        (and
                                         (HasType @x12 (FStar.Universe.raise_t a b @x0))
                                         (HasType @x13 (FStar.Universe.raise_t a b @x0)))
                                        ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.Universe.PCM.fst(28,38-28,88)
                                        (or
                                         label_3
                                         ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.Universe.PCM.fst(32,25-32,67)
                                         (iff
                                          ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(32,25-32,67)
                                          (Valid
                                           ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(32,25-32,67)
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (FStar.PCM.__proj__Mkpcm___item__composable@tok a)
                                               @x0)
                                              (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                             (FStar.Universe.downgrade_val a b @x0 @x12))
                                            (FStar.Universe.downgrade_val a b @x0 @x13)))
                                          ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(32,25-32,67)
                                          (Valid
                                           ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(32,25-32,67)
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (FStar.PCM.__proj__Mkpcm___item__composable@tok a)
                                               @x0)
                                              (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                             (FStar.Universe.downgrade_val a b @x0 @x13))
                                            (FStar.Universe.downgrade_val a b @x0 @x12))))))
                                       :qid @query.12))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(32,25-32,67)
                                     (forall ((@x12 Term))
                                      (! (implies
                                        (and
                                         (HasType
                                          @x12
                                          (FStar.PCM.symrel
                                           (U_max a b)
                                           (FStar.Universe.raise_t a b @x0)))
                                         ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.Universe.PCM.fst(32,25-32,67)
                                         (=
                                          (Tm_abs_7c0765b772565feca45f0a55f435abb3 a b @x0 @x1)
                                          @x12))
                                        ;; def=FStar.PCM.fst(37,2-37,23); use=FStar.Universe.PCM.fst(32,25-32,67)
                                        (forall ((@x13 Term) (@x14 Term))
                                         (! (implies
                                           (and
                                            (HasType @x13 (FStar.Universe.raise_t a b @x0))
                                            (HasType
                                             @x14
                                             (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a
                                              a
                                              b
                                              @x0
                                              @x1
                                              @x13)))
                                           ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(29,66-29,83)
                                           (or
                                            label_4
                                            ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(32,25-32,67)
                                            (Valid
                                             ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(32,25-32,67)
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (FStar.PCM.__proj__Mkpcm___item__composable@tok a)
                                                 @x0)
                                                (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                               (FStar.Universe.downgrade_val a b @x0 @x13))
                                              (FStar.Universe.downgrade_val a b @x0 @x14)))))
                                          :qid @query.14)))
                                       :qid @query.13))))
                                   :qid @query.11)))
                                :qid @query.10)))
                             :qid @query.9))
                           ;; def=FStar.Universe.PCM.fst(27,6-36,53); use=FStar.Universe.PCM.fst(27,6-36,53)
                           (forall ((@x8 Term) (@x9 Term))
                            (! (implies
                              (and
                               (HasType @x8 (FStar.Universe.raise_t a b @x0))
                               (HasType
                                @x9
                                (Tm_refine_a7be9b77110ec7c26b0a4f20038581d5 a b @x0 @x1 @x8)))
                              ;; def=Prims.fst(373,4-373,44); use=FStar.Universe.PCM.fst(27,6-36,53)
                              (forall ((@x10 Term))
                               (! (implies
                                 (and
                                  (HasType @x10 (Prims.pure_post U_zero Prims.unit))
                                  ;; def=Prims.fst(409,36-409,97); use=FStar.Universe.PCM.fst(32,25-32,67)
                                  (forall ((@x11 Term))
                                   (! (implies
                                     (and
                                      (or label_5 (HasType @x11 Prims.unit))
                                      ;; def=FStar.PCM.fst(38,10-38,32); use=FStar.Universe.PCM.fst(32,25-32,67)
                                      (or
                                       label_6
                                       ;; def=FStar.PCM.fst(38,10-38,32); use=FStar.Universe.PCM.fst(32,25-32,67)
                                       (=
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (FStar.PCM.__proj__Mkpcm___item__op@tok (U_max a b))
                                            (FStar.Universe.raise_t a b @x0))
                                           (FStar.PCM.Mkpcm_
                                            (U_max a b)
                                            (FStar.Universe.raise_t a b @x0)
                                            (Tm_abs_7c0765b772565feca45f0a55f435abb3 a b @x0 @x1)
                                            (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 a b @x0 @x1)
                                            (FStar.Universe.raise_val
                                             a
                                             b
                                             @x0
                                             (FStar.PCM.__proj__Mkpcm___item__one
                                              a
                                              @x0
                                              (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))))
                                          @x8)
                                         @x9)
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (FStar.PCM.__proj__Mkpcm___item__op@tok (U_max a b))
                                            (FStar.Universe.raise_t a b @x0))
                                           (FStar.PCM.Mkpcm_
                                            (U_max a b)
                                            (FStar.Universe.raise_t a b @x0)
                                            (Tm_abs_7c0765b772565feca45f0a55f435abb3 a b @x0 @x1)
                                            (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 a b @x0 @x1)
                                            (FStar.Universe.raise_val
                                             a
                                             b
                                             @x0
                                             (FStar.PCM.__proj__Mkpcm___item__one
                                              a
                                              @x0
                                              (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))))
                                          @x9)
                                         @x8))))
                                     ;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(32,25-32,67)
                                     (Valid
                                      ;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(32,25-32,67)
                                      (ApplyTT @x10 @x11)))
                                    :pattern
                                     (;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(32,25-32,67)
                                      (Valid
                                       ;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(32,25-32,67)
                                       (ApplyTT @x10 @x11)))
                                    :qid @query.17)))
                                 ;; def=Prims.fst(427,77-427,89); use=FStar.Universe.PCM.fst(32,25-32,67)
                                 (and
                                  ;; def=FStar.PCM.fst(37,6-37,22); use=FStar.Universe.PCM.fst(32,50-32,67)
                                  (or
                                   label_7
                                   ;; def=FStar.PCM.fst(37,6-37,22); use=FStar.Universe.PCM.fst(32,50-32,67)
                                   (Valid
                                    ;; def=FStar.PCM.fst(37,6-37,22); use=FStar.Universe.PCM.fst(32,50-32,67)
                                    (ApplyTT
                                     (ApplyTT
                                      (ApplyTT
                                       (ApplyTT
                                        (FStar.PCM.__proj__Mkpcm___item__composable@tok a)
                                        @x0)
                                       (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                      (FStar.Universe.downgrade_val a b @x0 @x8))
                                     (FStar.Universe.downgrade_val a b @x0 @x9))))
                                  ;; def=Prims.fst(322,2-322,58); use=FStar.Universe.PCM.fst(32,25-32,67)
                                  (forall ((@x11 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x11
                                       (Tm_refine_4dc0db20ce982e835fa3bce405185879 a b @x0 @x1 @x8))
                                      ;; def=Prims.fst(322,26-322,41); use=FStar.Universe.PCM.fst(32,25-32,67)
                                      (= @x11 (FStar.Universe.downgrade_val a b @x0 @x9)))
                                     ;; def=Prims.fst(409,36-409,97); use=FStar.Universe.PCM.fst(32,25-32,67)
                                     (forall ((@x12 Term))
                                      (! (implies
                                        (and
                                         (HasType @x12 Prims.unit)
                                         ;; def=FStar.PCM.fst(38,10-38,32); use=FStar.Universe.PCM.fst(32,25-32,67)
                                         (=
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok a) @x0)
                                             (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                            (FStar.Universe.downgrade_val a b @x0 @x8))
                                           (FStar.Universe.downgrade_val a b @x0 @x9))
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok a) @x0)
                                             (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                            (FStar.Universe.downgrade_val a b @x0 @x9))
                                           (FStar.Universe.downgrade_val a b @x0 @x8))))
                                        ;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(32,25-32,67)
                                        (Valid
                                         ;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(32,25-32,67)
                                         (ApplyTT @x10 @x12)))
                                       :qid @query.19)))
                                    :qid @query.18))))
                                :qid @query.16)))
                             :qid @query.15))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(27,6-36,53)
                           (forall ((@x8 Term))
                            (! (implies
                              (and
                               (HasType
                                @x8
                                (FStar.PCM.lem_commutative
                                 (U_max a b)
                                 (FStar.Universe.raise_t a b @x0)
                                 (FStar.PCM.Mkpcm_
                                  (U_max a b)
                                  (FStar.Universe.raise_t a b @x0)
                                  (Tm_abs_7c0765b772565feca45f0a55f435abb3 a b @x0 @x1)
                                  (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 a b @x0 @x1)
                                  (FStar.Universe.raise_val
                                   a
                                   b
                                   @x0
                                   (FStar.PCM.__proj__Mkpcm___item__one
                                    a
                                    @x0
                                    (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))))))
                               ;; def=FStar.PCM.fst(71,2-71,6); use=FStar.Universe.PCM.fst(27,6-36,53)
                               (= (Tm_abs_4881af01093f76a43a5adb376084fa02 a b @x0 @x1) @x8))
                              ;; def=Prims.fst(427,77-427,89); use=FStar.Universe.PCM.fst(27,6-36,53)
                              (and
                               ;; def=FStar.Universe.PCM.fst(27,6-36,53); use=FStar.Universe.PCM.fst(27,6-36,53)
                               (forall ((@x9 Term) (@x10 Term))
                                (! (implies
                                  (and
                                   (HasType @x9 (FStar.Universe.raise_t a b @x0))
                                   (HasType @x10 (FStar.Universe.raise_t a b @x0)))
                                  ;; def=FStar.Universe.PCM.fst(33,28-33,89); use=FStar.Universe.PCM.fst(33,28-33,89)
                                  (forall ((@x11 Term))
                                   (! (implies
                                     (HasType @x11 (FStar.Universe.raise_t a b @x0))
                                     ;; def=Prims.fst(322,2-322,58); use=FStar.Universe.PCM.fst(33,28-33,89)
                                     (and
                                      ;; def=Prims.fst(322,2-322,58); use=FStar.Universe.PCM.fst(33,28-33,89)
                                      (forall ((@x12 Term))
                                       (! (implies
                                         (and
                                          (HasType @x12 (Tm_type (U_max a b)))
                                          ;; def=Prims.fst(322,26-322,41); use=FStar.Universe.PCM.fst(33,28-33,89)
                                          (= @x12 (FStar.Universe.raise_t a b @x0)))
                                         ;; def=Prims.fst(322,2-322,58); use=FStar.Universe.PCM.fst(33,28-33,89)
                                         (forall ((@x13 Term))
                                          (! (implies
                                            (and
                                             (HasType @x13 (Tm_type (U_max a b)))
                                             ;; def=Prims.fst(322,26-322,41); use=FStar.Universe.PCM.fst(33,28-33,89)
                                             (= @x13 (FStar.Universe.raise_t a b @x0)))
                                            ;; def=Prims.fst(427,77-427,89); use=FStar.Universe.PCM.fst(33,28-33,89)
                                            (and
                                             ;; def=FStar.PCM.fst(24,48-24,78); use=FStar.Universe.PCM.fst(33,28-33,89)
                                             (forall ((@x14 Term) (@x15 Term))
                                              (! (implies
                                                (and
                                                 (HasType @x14 (FStar.Universe.raise_t a b @x0))
                                                 (HasType @x15 (FStar.Universe.raise_t a b @x0)))
                                                ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.Universe.PCM.fst(28,38-28,88)
                                                (or
                                                 label_8
                                                 ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                 (iff
                                                  ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                  (Valid
                                                   ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                        a)
                                                       @x0)
                                                      (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                     (FStar.Universe.downgrade_val a b @x0 @x14))
                                                    (FStar.Universe.downgrade_val a b @x0 @x15)))
                                                  ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                  (Valid
                                                   ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                        a)
                                                       @x0)
                                                      (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                     (FStar.Universe.downgrade_val a b @x0 @x15))
                                                    (FStar.Universe.downgrade_val a b @x0 @x14))))))
                                               :qid @query.25))
                                             ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(33,28-33,89)
                                             (forall ((@x14 Term))
                                              (! (implies
                                                (and
                                                 (HasType
                                                  @x14
                                                  (FStar.PCM.symrel
                                                   (U_max a b)
                                                   (FStar.Universe.raise_t a b @x0)))
                                                 ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                 (=
                                                  (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                   a
                                                   b
                                                   @x0
                                                   @x1)
                                                  @x14))
                                                ;; def=FStar.PCM.fst(44,6-44,51); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                (forall ((@x15 Term) (@x16 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType @x15 (FStar.Universe.raise_t a b @x0))
                                                    (HasType
                                                     @x16
                                                     (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a
                                                      a
                                                      b
                                                      @x0
                                                      @x1
                                                      @x15)))
                                                   ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(29,66-29,83)
                                                   (or
                                                    label_9
                                                    ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                    (Valid
                                                     ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                          a)
                                                         @x0)
                                                        (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                       (FStar.Universe.downgrade_val a b @x0 @x15))
                                                      (FStar.Universe.downgrade_val a b @x0 @x16)))))
                                                  :qid @query.27)))
                                               :qid @query.26))))
                                           :qid @query.24)))
                                        :qid @query.23))
                                      (implies
                                       ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.Universe.PCM.fst(33,28-33,89)
                                       (Valid
                                        ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.Universe.PCM.fst(33,28-33,89)
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                             (U_max a b))
                                            (FStar.Universe.raise_t a b @x0))
                                           (FStar.PCM.Mkpcm_
                                            (U_max a b)
                                            (FStar.Universe.raise_t a b @x0)
                                            (Tm_abs_7c0765b772565feca45f0a55f435abb3 a b @x0 @x1)
                                            (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 a b @x0 @x1)
                                            (FStar.Universe.raise_val
                                             a
                                             b
                                             @x0
                                             (FStar.PCM.__proj__Mkpcm___item__one
                                              a
                                              @x0
                                              (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))))
                                          @x10)
                                         @x11))
                                       ;; def=Prims.fst(322,2-322,58); use=FStar.Universe.PCM.fst(33,28-33,89)
                                       (forall ((@x12 Term))
                                        (! (implies
                                          (and
                                           (HasType @x12 (Tm_type (U_max a b)))
                                           ;; def=Prims.fst(322,26-322,41); use=FStar.Universe.PCM.fst(33,28-33,89)
                                           (= @x12 (FStar.Universe.raise_t a b @x0)))
                                          ;; def=Prims.fst(322,2-322,58); use=FStar.Universe.PCM.fst(33,28-33,89)
                                          (forall ((@x13 Term))
                                           (! (implies
                                             (and
                                              (HasType @x13 (Tm_type (U_max a b)))
                                              ;; def=Prims.fst(322,26-322,41); use=FStar.Universe.PCM.fst(33,28-33,89)
                                              (= @x13 (FStar.Universe.raise_t a b @x0)))
                                             ;; def=Prims.fst(427,77-427,89); use=FStar.Universe.PCM.fst(33,28-33,89)
                                             (and
                                              ;; def=FStar.PCM.fst(24,48-24,78); use=FStar.Universe.PCM.fst(33,28-33,89)
                                              (forall ((@x14 Term) (@x15 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x14 (FStar.Universe.raise_t a b @x0))
                                                  (HasType @x15 (FStar.Universe.raise_t a b @x0)))
                                                 ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.Universe.PCM.fst(28,38-28,88)
                                                 (or
                                                  label_10
                                                  ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                  (iff
                                                   ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                   (Valid
                                                    ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                         a)
                                                        @x0)
                                                       (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                      (FStar.Universe.downgrade_val a b @x0 @x14))
                                                     (FStar.Universe.downgrade_val a b @x0 @x15)))
                                                   ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                   (Valid
                                                    ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                         a)
                                                        @x0)
                                                       (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                      (FStar.Universe.downgrade_val a b @x0 @x15))
                                                     (FStar.Universe.downgrade_val a b @x0 @x14))))))
                                                :qid @query.30))
                                              ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(33,28-33,89)
                                              (forall ((@x14 Term))
                                               (! (implies
                                                 (and
                                                  (HasType
                                                   @x14
                                                   (FStar.PCM.symrel
                                                    (U_max a b)
                                                    (FStar.Universe.raise_t a b @x0)))
                                                  ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                  (=
                                                   (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                    a
                                                    b
                                                    @x0
                                                    @x1)
                                                   @x14))
                                                 ;; def=Prims.fst(427,77-427,89); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                 (and
                                                  ;; def=FStar.PCM.fst(44,6-44,51); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                  (forall ((@x15 Term) (@x16 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x15 (FStar.Universe.raise_t a b @x0))
                                                      (HasType
                                                       @x16
                                                       (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a
                                                        a
                                                        b
                                                        @x0
                                                        @x1
                                                        @x15)))
                                                     ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(29,66-29,83)
                                                     (or
                                                      label_11
                                                      ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                      (Valid
                                                       ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                            a)
                                                           @x0)
                                                          (FStar.PCM.__proj__Mkpcm__item__p
                                                           a
                                                           @x0
                                                           @x1))
                                                         (FStar.Universe.downgrade_val a b @x0 @x15))
                                                        (FStar.Universe.downgrade_val a b @x0 @x16)))))
                                                    :qid @query.32))
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                  (forall ((@x15 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType
                                                       @x15
                                                       (Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97
                                                        a
                                                        b
                                                        @x0
                                                        @x1))
                                                      ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                      (=
                                                       (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                        a
                                                        b
                                                        @x0
                                                        @x1)
                                                       @x15))
                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                     (forall ((@x16 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType
                                                          @x16
                                                          (FStar.PCM.pcm_
                                                           (U_max a b)
                                                           (FStar.Universe.raise_t a b @x0)))
                                                         ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                         (=
                                                          (FStar.PCM.Mkpcm_
                                                           (U_max a b)
                                                           (FStar.Universe.raise_t a b @x0)
                                                           (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                            a
                                                            b
                                                            @x0
                                                            @x1)
                                                           (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                            a
                                                            b
                                                            @x0
                                                            @x1)
                                                           (FStar.Universe.raise_val
                                                            a
                                                            b
                                                            @x0
                                                            (FStar.PCM.__proj__Mkpcm___item__one
                                                             a
                                                             @x0
                                                             (FStar.PCM.__proj__Mkpcm__item__p
                                                              a
                                                              @x0
                                                              @x1))))
                                                          @x16))
                                                        ;; def=Prims.fst(322,2-322,58); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                        (forall ((@x17 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType
                                                             @x17
                                                             (FStar.PCM.pcm_
                                                              (U_max a b)
                                                              (FStar.Universe.raise_t a b @x0)))
                                                            ;; def=Prims.fst(322,26-322,41); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                            (=
                                                             @x17
                                                             (FStar.PCM.Mkpcm_
                                                              (U_max a b)
                                                              (FStar.Universe.raise_t a b @x0)
                                                              (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                               a
                                                               b
                                                               @x0
                                                               @x1)
                                                              (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                               a
                                                               b
                                                               @x0
                                                               @x1)
                                                              (FStar.Universe.raise_val
                                                               a
                                                               b
                                                               @x0
                                                               (FStar.PCM.__proj__Mkpcm___item__one
                                                                a
                                                                @x0
                                                                (FStar.PCM.__proj__Mkpcm__item__p
                                                                 a
                                                                 @x0
                                                                 @x1)))))
                                                            ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                            (=
                                                             (FStar.PCM.Mkpcm_
                                                              (U_max a b)
                                                              (FStar.Universe.raise_t a b @x0)
                                                              (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                               a
                                                               b
                                                               @x0
                                                               @x1)
                                                              (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                               a
                                                               b
                                                               @x0
                                                               @x1)
                                                              (FStar.Universe.raise_val
                                                               a
                                                               b
                                                               @x0
                                                               (FStar.PCM.__proj__Mkpcm___item__one
                                                                a
                                                                @x0
                                                                (FStar.PCM.__proj__Mkpcm__item__p
                                                                 a
                                                                 @x0
                                                                 @x1))))
                                                             @x17))
                                                           ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                           (forall ((@x18 Term))
                                                            (! (implies
                                                              (HasType
                                                               @x18
                                                               (FStar.PCM.symrel
                                                                (U_max a b)
                                                                (FStar.Universe.raise_t a b @x0)))
                                                              ;; def=Prims.fst(427,77-427,89); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                              (and
                                                               ;; def=FStar.PCM.fst(24,48-24,78); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                               (forall ((@x19 Term) (@x20 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType
                                                                    @x19
                                                                    (FStar.Universe.raise_t a b @x0))
                                                                   (HasType
                                                                    @x20
                                                                    (FStar.Universe.raise_t a b @x0)))
                                                                  ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.Universe.PCM.fst(28,38-28,88)
                                                                  (or
                                                                   label_12
                                                                   ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                                   (iff
                                                                    ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                                    (Valid
                                                                     ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                                     (ApplyTT
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (ApplyTT
                                                                         (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                          a)
                                                                         @x0)
                                                                        (FStar.PCM.__proj__Mkpcm__item__p
                                                                         a
                                                                         @x0
                                                                         @x1))
                                                                       (FStar.Universe.downgrade_val
                                                                        a
                                                                        b
                                                                        @x0
                                                                        @x19))
                                                                      (FStar.Universe.downgrade_val
                                                                       a
                                                                       b
                                                                       @x0
                                                                       @x20)))
                                                                    ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                                    (Valid
                                                                     ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                                     (ApplyTT
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (ApplyTT
                                                                         (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                          a)
                                                                         @x0)
                                                                        (FStar.PCM.__proj__Mkpcm__item__p
                                                                         a
                                                                         @x0
                                                                         @x1))
                                                                       (FStar.Universe.downgrade_val
                                                                        a
                                                                        b
                                                                        @x0
                                                                        @x20))
                                                                      (FStar.Universe.downgrade_val
                                                                       a
                                                                       b
                                                                       @x0
                                                                       @x19))))))
                                                                 :qid @query.37))
                                                               ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                               (forall ((@x19 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType
                                                                    @x19
                                                                    (FStar.PCM.symrel
                                                                     (U_max a b)
                                                                     (FStar.Universe.raise_t a b @x0)))
                                                                   ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                                   (=
                                                                    (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                                     a
                                                                     b
                                                                     @x0
                                                                     @x1)
                                                                    @x19))
                                                                  ;; def=Prims.fst(427,77-427,89); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                                  (and
                                                                   ;; def=FStar.PCM.fst(44,6-44,51); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                                   (forall ((@x20 Term) (@x21 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType
                                                                        @x20
                                                                        (FStar.Universe.raise_t
                                                                         a
                                                                         b
                                                                         @x0))
                                                                       (HasType
                                                                        @x21
                                                                        (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a
                                                                         a
                                                                         b
                                                                         @x0
                                                                         @x1
                                                                         @x20)))
                                                                      ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(29,66-29,83)
                                                                      (or
                                                                       label_13
                                                                       ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                                       (Valid
                                                                        ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                                        (ApplyTT
                                                                         (ApplyTT
                                                                          (ApplyTT
                                                                           (ApplyTT
                                                                            (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                             a)
                                                                            @x0)
                                                                           (FStar.PCM.__proj__Mkpcm__item__p
                                                                            a
                                                                            @x0
                                                                            @x1))
                                                                          (FStar.Universe.downgrade_val
                                                                           a
                                                                           b
                                                                           @x0
                                                                           @x20))
                                                                         (FStar.Universe.downgrade_val
                                                                          a
                                                                          b
                                                                          @x0
                                                                          @x21)))))
                                                                     :qid @query.39))
                                                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                                   (forall ((@x20 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType
                                                                        @x20
                                                                        (Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97
                                                                         a
                                                                         b
                                                                         @x0
                                                                         @x1))
                                                                       ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                                       (=
                                                                        (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                                         a
                                                                         b
                                                                         @x0
                                                                         @x1)
                                                                        @x20))
                                                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                                      (forall ((@x21 Term))
                                                                       (! (implies
                                                                         (and
                                                                          (HasType
                                                                           @x21
                                                                           (FStar.PCM.pcm_
                                                                            (U_max a b)
                                                                            (FStar.Universe.raise_t
                                                                             a
                                                                             b
                                                                             @x0)))
                                                                          ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                                          (=
                                                                           (FStar.PCM.Mkpcm_
                                                                            (U_max a b)
                                                                            (FStar.Universe.raise_t
                                                                             a
                                                                             b
                                                                             @x0)
                                                                            (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                                             a
                                                                             b
                                                                             @x0
                                                                             @x1)
                                                                            (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                                             a
                                                                             b
                                                                             @x0
                                                                             @x1)
                                                                            (FStar.Universe.raise_val
                                                                             a
                                                                             b
                                                                             @x0
                                                                             (FStar.PCM.__proj__Mkpcm___item__one
                                                                              a
                                                                              @x0
                                                                              (FStar.PCM.__proj__Mkpcm__item__p
                                                                               a
                                                                               @x0
                                                                               @x1))))
                                                                           @x21))
                                                                         ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.PCM.fst(44,49-44,50)
                                                                         (or
                                                                          label_14
                                                                          ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                                          (Valid
                                                                           ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(33,28-33,89)
                                                                           (ApplyTT
                                                                            (ApplyTT
                                                                             (ApplyTT
                                                                              (ApplyTT
                                                                               (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                                (U_max a b))
                                                                               (FStar.Universe.raise_t
                                                                                a
                                                                                b
                                                                                @x0))
                                                                              (FStar.PCM.Mkpcm_
                                                                               (U_max a b)
                                                                               (FStar.Universe.raise_t
                                                                                a
                                                                                b
                                                                                @x0)
                                                                               (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                                                a
                                                                                b
                                                                                @x0
                                                                                @x1)
                                                                               (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                                                a
                                                                                b
                                                                                @x0
                                                                                @x1)
                                                                               (FStar.Universe.raise_val
                                                                                a
                                                                                b
                                                                                @x0
                                                                                (FStar.PCM.__proj__Mkpcm___item__one
                                                                                 a
                                                                                 @x0
                                                                                 (FStar.PCM.__proj__Mkpcm__item__p
                                                                                  a
                                                                                  @x0
                                                                                  @x1)))))
                                                                             @x10)
                                                                            @x11))))
                                                                        :qid @query.41)))
                                                                     :qid @query.40))))
                                                                 :qid @query.38))))
                                                             :qid @query.36)))
                                                          :qid @query.35)))
                                                       :qid @query.34)))
                                                    :qid @query.33))))
                                                :qid @query.31))))
                                            :qid @query.29)))
                                         :qid @query.28)))))
                                    :qid @query.22)))
                                 :qid @query.21))
                               ;; def=FStar.Universe.PCM.fst(27,6-36,53); use=FStar.Universe.PCM.fst(27,6-36,53)
                               (forall ((@x9 Term) (@x10 Term) (@x11 Term))
                                (! (implies
                                  (and
                                   (HasType @x9 (FStar.Universe.raise_t a b @x0))
                                   (HasType @x10 (FStar.Universe.raise_t a b @x0))
                                   (HasType
                                    @x11
                                    (Tm_refine_13a7a6799d81684284509c9ab2f41cef a b @x0 @x1 @x10 @x9)))
                                  ;; def=Prims.fst(373,4-373,44); use=FStar.Universe.PCM.fst(27,6-36,53)
                                  (forall ((@x12 Term))
                                   (! (implies
                                     (and
                                      (HasType @x12 (Prims.pure_post U_zero Prims.unit))
                                      ;; def=Prims.fst(409,36-409,97); use=FStar.Universe.PCM.fst(33,28-33,89)
                                      (forall ((@x13 Term))
                                       (! (implies
                                         (and
                                          (or label_15 (HasType @x13 Prims.unit))
                                          ;; def=FStar.PCM.fst(45,9-45,25); use=FStar.Universe.PCM.fst(33,28-33,89)
                                          (or
                                           label_16
                                           ;; def=FStar.PCM.fst(45,9-45,25); use=FStar.Universe.PCM.fst(33,28-33,89)
                                           (Valid
                                            ;; def=FStar.PCM.fst(45,9-45,25); use=FStar.Universe.PCM.fst(33,28-33,89)
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                 (U_max a b))
                                                (FStar.Universe.raise_t a b @x0))
                                               (FStar.PCM.Mkpcm_
                                                (U_max a b)
                                                (FStar.Universe.raise_t a b @x0)
                                                (Tm_abs_7c0765b772565feca45f0a55f435abb3 a b @x0 @x1)
                                                (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 a b @x0 @x1)
                                                (FStar.Universe.raise_val
                                                 a
                                                 b
                                                 @x0
                                                 (FStar.PCM.__proj__Mkpcm___item__one
                                                  a
                                                  @x0
                                                  (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))))
                                              @x9)
                                             @x10)))
                                          ;; def=FStar.PCM.fst(46,9-46,34); use=FStar.Universe.PCM.fst(33,28-33,89)
                                          (or
                                           label_17
                                           ;; def=FStar.PCM.fst(46,9-46,34); use=FStar.Universe.PCM.fst(33,28-33,89)
                                           (Valid
                                            ;; def=FStar.PCM.fst(46,9-46,34); use=FStar.Universe.PCM.fst(33,28-33,89)
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                 (U_max a b))
                                                (FStar.Universe.raise_t a b @x0))
                                               (FStar.PCM.Mkpcm_
                                                (U_max a b)
                                                (FStar.Universe.raise_t a b @x0)
                                                (Tm_abs_7c0765b772565feca45f0a55f435abb3 a b @x0 @x1)
                                                (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 a b @x0 @x1)
                                                (FStar.Universe.raise_val
                                                 a
                                                 b
                                                 @x0
                                                 (FStar.PCM.__proj__Mkpcm___item__one
                                                  a
                                                  @x0
                                                  (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))))
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                   (U_max a b))
                                                  (FStar.Universe.raise_t a b @x0))
                                                 (FStar.PCM.Mkpcm_
                                                  (U_max a b)
                                                  (FStar.Universe.raise_t a b @x0)
                                                  (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                   a
                                                   b
                                                   @x0
                                                   @x1)
                                                  (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                   a
                                                   b
                                                   @x0
                                                   @x1)
                                                  (FStar.Universe.raise_val
                                                   a
                                                   b
                                                   @x0
                                                   (FStar.PCM.__proj__Mkpcm___item__one
                                                    a
                                                    @x0
                                                    (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))))
                                                @x9)
                                               @x10))
                                             @x11)))
                                          ;; def=FStar.PCM.fst(47,9-47,47); use=FStar.Universe.PCM.fst(33,28-33,89)
                                          (or
                                           label_18
                                           ;; def=FStar.PCM.fst(47,9-47,47); use=FStar.Universe.PCM.fst(33,28-33,89)
                                           (=
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (FStar.PCM.__proj__Mkpcm___item__op@tok (U_max a b))
                                                (FStar.Universe.raise_t a b @x0))
                                               (FStar.PCM.Mkpcm_
                                                (U_max a b)
                                                (FStar.Universe.raise_t a b @x0)
                                                (Tm_abs_7c0765b772565feca45f0a55f435abb3 a b @x0 @x1)
                                                (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 a b @x0 @x1)
                                                (FStar.Universe.raise_val
                                                 a
                                                 b
                                                 @x0
                                                 (FStar.PCM.__proj__Mkpcm___item__one
                                                  a
                                                  @x0
                                                  (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))))
                                              @x9)
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (FStar.PCM.__proj__Mkpcm___item__op@tok (U_max a b))
                                                 (FStar.Universe.raise_t a b @x0))
                                                (FStar.PCM.Mkpcm_
                                                 (U_max a b)
                                                 (FStar.Universe.raise_t a b @x0)
                                                 (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                  a
                                                  b
                                                  @x0
                                                  @x1)
                                                 (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                  a
                                                  b
                                                  @x0
                                                  @x1)
                                                 (FStar.Universe.raise_val
                                                  a
                                                  b
                                                  @x0
                                                  (FStar.PCM.__proj__Mkpcm___item__one
                                                   a
                                                   @x0
                                                   (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))))
                                               @x10)
                                              @x11))
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (FStar.PCM.__proj__Mkpcm___item__op@tok (U_max a b))
                                                (FStar.Universe.raise_t a b @x0))
                                               (FStar.PCM.Mkpcm_
                                                (U_max a b)
                                                (FStar.Universe.raise_t a b @x0)
                                                (Tm_abs_7c0765b772565feca45f0a55f435abb3 a b @x0 @x1)
                                                (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 a b @x0 @x1)
                                                (FStar.Universe.raise_val
                                                 a
                                                 b
                                                 @x0
                                                 (FStar.PCM.__proj__Mkpcm___item__one
                                                  a
                                                  @x0
                                                  (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))))
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                   (U_max a b))
                                                  (FStar.Universe.raise_t a b @x0))
                                                 (FStar.PCM.Mkpcm_
                                                  (U_max a b)
                                                  (FStar.Universe.raise_t a b @x0)
                                                  (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                   a
                                                   b
                                                   @x0
                                                   @x1)
                                                  (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                   a
                                                   b
                                                   @x0
                                                   @x1)
                                                  (FStar.Universe.raise_val
                                                   a
                                                   b
                                                   @x0
                                                   (FStar.PCM.__proj__Mkpcm___item__one
                                                    a
                                                    @x0
                                                    (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))))
                                                @x9)
                                               @x10))
                                             @x11))))
                                         ;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(33,28-33,89)
                                         (Valid
                                          ;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(33,28-33,89)
                                          (ApplyTT @x12 @x13)))
                                        :pattern
                                         (;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(33,28-33,89)
                                          (Valid
                                           ;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(33,28-33,89)
                                           (ApplyTT @x12 @x13)))
                                        :qid @query.44)))
                                     ;; def=Prims.fst(427,77-427,89); use=FStar.Universe.PCM.fst(33,28-33,89)
                                     (and
                                      ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.Universe.PCM.fst(33,72-33,89)
                                      (or
                                       label_19
                                       ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.Universe.PCM.fst(33,72-33,89)
                                       (Valid
                                        ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.Universe.PCM.fst(33,72-33,89)
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (FStar.PCM.__proj__Mkpcm___item__composable@tok a)
                                            @x0)
                                           (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                          (FStar.Universe.downgrade_val a b @x0 @x10))
                                         (FStar.Universe.downgrade_val a b @x0 @x11))))
                                      ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.Universe.PCM.fst(33,72-33,89)
                                      (or
                                       label_20
                                       ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.Universe.PCM.fst(33,72-33,89)
                                       (Valid
                                        ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.Universe.PCM.fst(33,72-33,89)
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (FStar.PCM.__proj__Mkpcm___item__composable@tok a)
                                            @x0)
                                           (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                          (FStar.Universe.downgrade_val a b @x0 @x9))
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok a) @x0)
                                            (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                           (FStar.Universe.downgrade_val a b @x0 @x10))
                                          (FStar.Universe.downgrade_val a b @x0 @x11)))))
                                      ;; def=Prims.fst(322,2-322,58); use=FStar.Universe.PCM.fst(33,28-33,89)
                                      (forall ((@x13 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x13
                                           (Tm_refine_94baf4592b26b3c71d18513f8cd51706
                                            a
                                            b
                                            @x0
                                            @x1
                                            @x10
                                            @x9))
                                          ;; def=Prims.fst(322,26-322,41); use=FStar.Universe.PCM.fst(33,28-33,89)
                                          (= @x13 (FStar.Universe.downgrade_val a b @x0 @x11)))
                                         ;; def=Prims.fst(409,36-409,97); use=FStar.Universe.PCM.fst(33,28-33,89)
                                         (forall ((@x14 Term))
                                          (! (implies
                                            (and
                                             (HasType @x14 Prims.unit)
                                             ;; def=FStar.PCM.fst(45,9-45,25); use=FStar.Universe.PCM.fst(33,28-33,89)
                                             (Valid
                                              ;; def=FStar.PCM.fst(45,9-45,25); use=FStar.Universe.PCM.fst(33,28-33,89)
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (FStar.PCM.__proj__Mkpcm___item__composable@tok a)
                                                  @x0)
                                                 (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                (FStar.Universe.downgrade_val a b @x0 @x9))
                                               (FStar.Universe.downgrade_val a b @x0 @x10)))
                                             ;; def=FStar.PCM.fst(46,9-46,34); use=FStar.Universe.PCM.fst(33,28-33,89)
                                             (Valid
                                              ;; def=FStar.PCM.fst(46,9-46,34); use=FStar.Universe.PCM.fst(33,28-33,89)
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (FStar.PCM.__proj__Mkpcm___item__composable@tok a)
                                                  @x0)
                                                 (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (FStar.PCM.__proj__Mkpcm___item__op@tok a)
                                                    @x0)
                                                   (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                  (FStar.Universe.downgrade_val a b @x0 @x9))
                                                 (FStar.Universe.downgrade_val a b @x0 @x10)))
                                               (FStar.Universe.downgrade_val a b @x0 @x11)))
                                             ;; def=FStar.PCM.fst(47,9-47,47); use=FStar.Universe.PCM.fst(33,28-33,89)
                                             (=
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (FStar.PCM.__proj__Mkpcm___item__op@tok a)
                                                  @x0)
                                                 (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                (FStar.Universe.downgrade_val a b @x0 @x9))
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (FStar.PCM.__proj__Mkpcm___item__op@tok a)
                                                   @x0)
                                                  (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                 (FStar.Universe.downgrade_val a b @x0 @x10))
                                                (FStar.Universe.downgrade_val a b @x0 @x11)))
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (FStar.PCM.__proj__Mkpcm___item__op@tok a)
                                                  @x0)
                                                 (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (FStar.PCM.__proj__Mkpcm___item__op@tok a)
                                                    @x0)
                                                   (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                  (FStar.Universe.downgrade_val a b @x0 @x9))
                                                 (FStar.Universe.downgrade_val a b @x0 @x10)))
                                               (FStar.Universe.downgrade_val a b @x0 @x11))))
                                            ;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(33,28-33,89)
                                            (Valid
                                             ;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(33,28-33,89)
                                             (ApplyTT @x12 @x14)))
                                           :qid @query.46)))
                                        :qid @query.45))))
                                    :qid @query.43)))
                                 :qid @query.42))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(27,6-36,53)
                               (forall ((@x9 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x9
                                    (FStar.PCM.lem_assoc_l
                                     (U_max a b)
                                     (FStar.Universe.raise_t a b @x0)
                                     (FStar.PCM.Mkpcm_
                                      (U_max a b)
                                      (FStar.Universe.raise_t a b @x0)
                                      (Tm_abs_7c0765b772565feca45f0a55f435abb3 a b @x0 @x1)
                                      (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 a b @x0 @x1)
                                      (FStar.Universe.raise_val
                                       a
                                       b
                                       @x0
                                       (FStar.PCM.__proj__Mkpcm___item__one
                                        a
                                        @x0
                                        (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))))))
                                   ;; def=FStar.PCM.fst(72,2-72,7); use=FStar.Universe.PCM.fst(27,6-36,53)
                                   (= (Tm_abs_baceb0d55c3423fa7bfdb76242283e2c a b @x0 @x1) @x9))
                                  ;; def=Prims.fst(427,77-427,89); use=FStar.Universe.PCM.fst(27,6-36,53)
                                  (and
                                   ;; def=FStar.Universe.PCM.fst(27,6-36,53); use=FStar.Universe.PCM.fst(27,6-36,53)
                                   (forall ((@x10 Term) (@x11 Term))
                                    (! (implies
                                      (and
                                       (HasType @x10 (FStar.Universe.raise_t a b @x0))
                                       (HasType @x11 (FStar.Universe.raise_t a b @x0)))
                                      ;; def=FStar.Universe.PCM.fst(34,30-34,93); use=FStar.Universe.PCM.fst(34,30-34,93)
                                      (forall ((@x12 Term))
                                       (! (implies
                                         (HasType @x12 (FStar.Universe.raise_t a b @x0))
                                         ;; def=Prims.fst(322,2-322,58); use=FStar.Universe.PCM.fst(34,30-34,93)
                                         (and
                                          ;; def=Prims.fst(322,2-322,58); use=FStar.Universe.PCM.fst(34,30-34,93)
                                          (forall ((@x13 Term))
                                           (! (implies
                                             (and
                                              (HasType @x13 (Tm_type (U_max a b)))
                                              ;; def=Prims.fst(322,26-322,41); use=FStar.Universe.PCM.fst(34,30-34,93)
                                              (= @x13 (FStar.Universe.raise_t a b @x0)))
                                             ;; def=Prims.fst(322,2-322,58); use=FStar.Universe.PCM.fst(34,30-34,93)
                                             (forall ((@x14 Term))
                                              (! (implies
                                                (and
                                                 (HasType @x14 (Tm_type (U_max a b)))
                                                 ;; def=Prims.fst(322,26-322,41); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                 (= @x14 (FStar.Universe.raise_t a b @x0)))
                                                ;; def=Prims.fst(427,77-427,89); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                (and
                                                 ;; def=FStar.PCM.fst(24,48-24,78); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                 (forall ((@x15 Term) (@x16 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x15 (FStar.Universe.raise_t a b @x0))
                                                     (HasType @x16 (FStar.Universe.raise_t a b @x0)))
                                                    ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.Universe.PCM.fst(28,38-28,88)
                                                    (or
                                                     label_21
                                                     ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                     (iff
                                                      ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                      (Valid
                                                       ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                            a)
                                                           @x0)
                                                          (FStar.PCM.__proj__Mkpcm__item__p
                                                           a
                                                           @x0
                                                           @x1))
                                                         (FStar.Universe.downgrade_val a b @x0 @x15))
                                                        (FStar.Universe.downgrade_val a b @x0 @x16)))
                                                      ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                      (Valid
                                                       ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                            a)
                                                           @x0)
                                                          (FStar.PCM.__proj__Mkpcm__item__p
                                                           a
                                                           @x0
                                                           @x1))
                                                         (FStar.Universe.downgrade_val a b @x0 @x16))
                                                        (FStar.Universe.downgrade_val a b @x0 @x15))))))
                                                   :qid @query.52))
                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                 (forall ((@x15 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType
                                                      @x15
                                                      (FStar.PCM.symrel
                                                       (U_max a b)
                                                       (FStar.Universe.raise_t a b @x0)))
                                                     ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                     (=
                                                      (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                       a
                                                       b
                                                       @x0
                                                       @x1)
                                                      @x15))
                                                    ;; def=FStar.PCM.fst(54,7-55,32); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                    (forall ((@x16 Term) (@x17 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType
                                                         @x16
                                                         (FStar.Universe.raise_t a b @x0))
                                                        (HasType
                                                         @x17
                                                         (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a
                                                          a
                                                          b
                                                          @x0
                                                          @x1
                                                          @x16)))
                                                       ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(29,66-29,83)
                                                       (or
                                                        label_22
                                                        ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                        (Valid
                                                         ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (ApplyTT
                                                            (ApplyTT
                                                             (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                              a)
                                                             @x0)
                                                            (FStar.PCM.__proj__Mkpcm__item__p
                                                             a
                                                             @x0
                                                             @x1))
                                                           (FStar.Universe.downgrade_val
                                                            a
                                                            b
                                                            @x0
                                                            @x16))
                                                          (FStar.Universe.downgrade_val a b @x0 @x17)))))
                                                      :qid @query.54)))
                                                   :qid @query.53))))
                                               :qid @query.51)))
                                            :qid @query.50))
                                          (implies
                                           ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.Universe.PCM.fst(34,30-34,93)
                                           (Valid
                                            ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.Universe.PCM.fst(34,30-34,93)
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                 (U_max a b))
                                                (FStar.Universe.raise_t a b @x0))
                                               (FStar.PCM.Mkpcm_
                                                (U_max a b)
                                                (FStar.Universe.raise_t a b @x0)
                                                (Tm_abs_7c0765b772565feca45f0a55f435abb3 a b @x0 @x1)
                                                (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 a b @x0 @x1)
                                                (FStar.Universe.raise_val
                                                 a
                                                 b
                                                 @x0
                                                 (FStar.PCM.__proj__Mkpcm___item__one
                                                  a
                                                  @x0
                                                  (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))))
                                              @x10)
                                             @x11))
                                           ;; def=Prims.fst(322,2-322,58); use=FStar.Universe.PCM.fst(34,30-34,93)
                                           (forall ((@x13 Term))
                                            (! (implies
                                              (and
                                               (HasType @x13 (Tm_type (U_max a b)))
                                               ;; def=Prims.fst(322,26-322,41); use=FStar.Universe.PCM.fst(34,30-34,93)
                                               (= @x13 (FStar.Universe.raise_t a b @x0)))
                                              ;; def=Prims.fst(322,2-322,58); use=FStar.Universe.PCM.fst(34,30-34,93)
                                              (forall ((@x14 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x14 (Tm_type (U_max a b)))
                                                  ;; def=Prims.fst(322,26-322,41); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                  (= @x14 (FStar.Universe.raise_t a b @x0)))
                                                 ;; def=Prims.fst(427,77-427,89); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                 (and
                                                  ;; def=FStar.PCM.fst(24,48-24,78); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                  (forall ((@x15 Term) (@x16 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x15 (FStar.Universe.raise_t a b @x0))
                                                      (HasType @x16 (FStar.Universe.raise_t a b @x0)))
                                                     ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.Universe.PCM.fst(28,38-28,88)
                                                     (or
                                                      label_23
                                                      ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                      (iff
                                                       ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                       (Valid
                                                        ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                        (ApplyTT
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (ApplyTT
                                                            (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                             a)
                                                            @x0)
                                                           (FStar.PCM.__proj__Mkpcm__item__p
                                                            a
                                                            @x0
                                                            @x1))
                                                          (FStar.Universe.downgrade_val a b @x0 @x15))
                                                         (FStar.Universe.downgrade_val a b @x0 @x16)))
                                                       ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                       (Valid
                                                        ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                        (ApplyTT
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (ApplyTT
                                                            (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                             a)
                                                            @x0)
                                                           (FStar.PCM.__proj__Mkpcm__item__p
                                                            a
                                                            @x0
                                                            @x1))
                                                          (FStar.Universe.downgrade_val a b @x0 @x16))
                                                         (FStar.Universe.downgrade_val a b @x0 @x15))))))
                                                    :qid @query.57))
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                  (forall ((@x15 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType
                                                       @x15
                                                       (FStar.PCM.symrel
                                                        (U_max a b)
                                                        (FStar.Universe.raise_t a b @x0)))
                                                      ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                      (=
                                                       (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                        a
                                                        b
                                                        @x0
                                                        @x1)
                                                       @x15))
                                                     ;; def=Prims.fst(427,77-427,89); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                     (and
                                                      ;; def=FStar.PCM.fst(54,7-55,32); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                      (forall ((@x16 Term) (@x17 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType
                                                           @x16
                                                           (FStar.Universe.raise_t a b @x0))
                                                          (HasType
                                                           @x17
                                                           (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a
                                                            a
                                                            b
                                                            @x0
                                                            @x1
                                                            @x16)))
                                                         ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(29,66-29,83)
                                                         (or
                                                          label_24
                                                          ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                          (Valid
                                                           ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                           (ApplyTT
                                                            (ApplyTT
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                a)
                                                               @x0)
                                                              (FStar.PCM.__proj__Mkpcm__item__p
                                                               a
                                                               @x0
                                                               @x1))
                                                             (FStar.Universe.downgrade_val
                                                              a
                                                              b
                                                              @x0
                                                              @x16))
                                                            (FStar.Universe.downgrade_val
                                                             a
                                                             b
                                                             @x0
                                                             @x17)))))
                                                        :qid @query.59))
                                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                      (forall ((@x16 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType
                                                           @x16
                                                           (Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97
                                                            a
                                                            b
                                                            @x0
                                                            @x1))
                                                          ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                          (=
                                                           (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                            a
                                                            b
                                                            @x0
                                                            @x1)
                                                           @x16))
                                                         ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                         (forall ((@x17 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType
                                                              @x17
                                                              (FStar.PCM.pcm_
                                                               (U_max a b)
                                                               (FStar.Universe.raise_t a b @x0)))
                                                             ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                             (=
                                                              (FStar.PCM.Mkpcm_
                                                               (U_max a b)
                                                               (FStar.Universe.raise_t a b @x0)
                                                               (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                                a
                                                                b
                                                                @x0
                                                                @x1)
                                                               (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                                a
                                                                b
                                                                @x0
                                                                @x1)
                                                               (FStar.Universe.raise_val
                                                                a
                                                                b
                                                                @x0
                                                                (FStar.PCM.__proj__Mkpcm___item__one
                                                                 a
                                                                 @x0
                                                                 (FStar.PCM.__proj__Mkpcm__item__p
                                                                  a
                                                                  @x0
                                                                  @x1))))
                                                              @x17))
                                                            ;; def=Prims.fst(322,2-322,58); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                            (forall ((@x18 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType
                                                                 @x18
                                                                 (FStar.PCM.pcm_
                                                                  (U_max a b)
                                                                  (FStar.Universe.raise_t a b @x0)))
                                                                ;; def=Prims.fst(322,26-322,41); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                                (=
                                                                 @x18
                                                                 (FStar.PCM.Mkpcm_
                                                                  (U_max a b)
                                                                  (FStar.Universe.raise_t a b @x0)
                                                                  (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                                   a
                                                                   b
                                                                   @x0
                                                                   @x1)
                                                                  (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                                   a
                                                                   b
                                                                   @x0
                                                                   @x1)
                                                                  (FStar.Universe.raise_val
                                                                   a
                                                                   b
                                                                   @x0
                                                                   (FStar.PCM.__proj__Mkpcm___item__one
                                                                    a
                                                                    @x0
                                                                    (FStar.PCM.__proj__Mkpcm__item__p
                                                                     a
                                                                     @x0
                                                                     @x1)))))
                                                                ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                                (=
                                                                 (FStar.PCM.Mkpcm_
                                                                  (U_max a b)
                                                                  (FStar.Universe.raise_t a b @x0)
                                                                  (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                                   a
                                                                   b
                                                                   @x0
                                                                   @x1)
                                                                  (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                                   a
                                                                   b
                                                                   @x0
                                                                   @x1)
                                                                  (FStar.Universe.raise_val
                                                                   a
                                                                   b
                                                                   @x0
                                                                   (FStar.PCM.__proj__Mkpcm___item__one
                                                                    a
                                                                    @x0
                                                                    (FStar.PCM.__proj__Mkpcm__item__p
                                                                     a
                                                                     @x0
                                                                     @x1))))
                                                                 @x18))
                                                               ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                               (forall ((@x19 Term))
                                                                (! (implies
                                                                  (HasType
                                                                   @x19
                                                                   (FStar.PCM.symrel
                                                                    (U_max a b)
                                                                    (FStar.Universe.raise_t a b @x0)))
                                                                  ;; def=Prims.fst(427,77-427,89); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                                  (and
                                                                   ;; def=FStar.PCM.fst(24,48-24,78); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                                   (forall ((@x20 Term) (@x21 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType
                                                                        @x20
                                                                        (FStar.Universe.raise_t
                                                                         a
                                                                         b
                                                                         @x0))
                                                                       (HasType
                                                                        @x21
                                                                        (FStar.Universe.raise_t
                                                                         a
                                                                         b
                                                                         @x0)))
                                                                      ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.Universe.PCM.fst(28,38-28,88)
                                                                      (or
                                                                       label_25
                                                                       ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                                       (iff
                                                                        ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                                        (Valid
                                                                         ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                                         (ApplyTT
                                                                          (ApplyTT
                                                                           (ApplyTT
                                                                            (ApplyTT
                                                                             (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                              a)
                                                                             @x0)
                                                                            (FStar.PCM.__proj__Mkpcm__item__p
                                                                             a
                                                                             @x0
                                                                             @x1))
                                                                           (FStar.Universe.downgrade_val
                                                                            a
                                                                            b
                                                                            @x0
                                                                            @x20))
                                                                          (FStar.Universe.downgrade_val
                                                                           a
                                                                           b
                                                                           @x0
                                                                           @x21)))
                                                                        ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                                        (Valid
                                                                         ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                                         (ApplyTT
                                                                          (ApplyTT
                                                                           (ApplyTT
                                                                            (ApplyTT
                                                                             (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                              a)
                                                                             @x0)
                                                                            (FStar.PCM.__proj__Mkpcm__item__p
                                                                             a
                                                                             @x0
                                                                             @x1))
                                                                           (FStar.Universe.downgrade_val
                                                                            a
                                                                            b
                                                                            @x0
                                                                            @x21))
                                                                          (FStar.Universe.downgrade_val
                                                                           a
                                                                           b
                                                                           @x0
                                                                           @x20))))))
                                                                     :qid @query.64))
                                                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                                   (forall ((@x20 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType
                                                                        @x20
                                                                        (FStar.PCM.symrel
                                                                         (U_max a b)
                                                                         (FStar.Universe.raise_t
                                                                          a
                                                                          b
                                                                          @x0)))
                                                                       ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                                       (=
                                                                        (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                                         a
                                                                         b
                                                                         @x0
                                                                         @x1)
                                                                        @x20))
                                                                      ;; def=Prims.fst(427,77-427,89); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                                      (and
                                                                       ;; def=FStar.PCM.fst(54,7-55,32); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                                       (forall
                                                                         ((@x21 Term) (@x22 Term))
                                                                        (! (implies
                                                                          (and
                                                                           (HasType
                                                                            @x21
                                                                            (FStar.Universe.raise_t
                                                                             a
                                                                             b
                                                                             @x0))
                                                                           (HasType
                                                                            @x22
                                                                            (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a
                                                                             a
                                                                             b
                                                                             @x0
                                                                             @x1
                                                                             @x21)))
                                                                          ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(29,66-29,83)
                                                                          (or
                                                                           label_26
                                                                           ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                                           (Valid
                                                                            ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                                            (ApplyTT
                                                                             (ApplyTT
                                                                              (ApplyTT
                                                                               (ApplyTT
                                                                                (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                                 a)
                                                                                @x0)
                                                                               (FStar.PCM.__proj__Mkpcm__item__p
                                                                                a
                                                                                @x0
                                                                                @x1))
                                                                              (FStar.Universe.downgrade_val
                                                                               a
                                                                               b
                                                                               @x0
                                                                               @x21))
                                                                             (FStar.Universe.downgrade_val
                                                                              a
                                                                              b
                                                                              @x0
                                                                              @x22)))))
                                                                         :qid @query.66))
                                                                       ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                                       (forall ((@x21 Term))
                                                                        (! (implies
                                                                          (and
                                                                           (HasType
                                                                            @x21
                                                                            (Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97
                                                                             a
                                                                             b
                                                                             @x0
                                                                             @x1))
                                                                           ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                                           (=
                                                                            (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                                             a
                                                                             b
                                                                             @x0
                                                                             @x1)
                                                                            @x21))
                                                                          ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                                          (forall ((@x22 Term))
                                                                           (! (implies
                                                                             (and
                                                                              (HasType
                                                                               @x22
                                                                               (FStar.PCM.pcm_
                                                                                (U_max a b)
                                                                                (FStar.Universe.raise_t
                                                                                 a
                                                                                 b
                                                                                 @x0)))
                                                                              ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                                              (=
                                                                               (FStar.PCM.Mkpcm_
                                                                                (U_max a b)
                                                                                (FStar.Universe.raise_t
                                                                                 a
                                                                                 b
                                                                                 @x0)
                                                                                (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                                                 a
                                                                                 b
                                                                                 @x0
                                                                                 @x1)
                                                                                (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                                                 a
                                                                                 b
                                                                                 @x0
                                                                                 @x1)
                                                                                (FStar.Universe.raise_val
                                                                                 a
                                                                                 b
                                                                                 @x0
                                                                                 (FStar.PCM.__proj__Mkpcm___item__one
                                                                                  a
                                                                                  @x0
                                                                                  (FStar.PCM.__proj__Mkpcm__item__p
                                                                                   a
                                                                                   @x0
                                                                                   @x1))))
                                                                               @x22))
                                                                             ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(34,23-34,24)
                                                                             (or
                                                                              label_27
                                                                              ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                                              (Valid
                                                                               ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                                               (ApplyTT
                                                                                (ApplyTT
                                                                                 (ApplyTT
                                                                                  (ApplyTT
                                                                                   (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                                    (U_max a b))
                                                                                   (FStar.Universe.raise_t
                                                                                    a
                                                                                    b
                                                                                    @x0))
                                                                                  (FStar.PCM.Mkpcm_
                                                                                   (U_max a b)
                                                                                   (FStar.Universe.raise_t
                                                                                    a
                                                                                    b
                                                                                    @x0)
                                                                                   (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                                                    a
                                                                                    b
                                                                                    @x0
                                                                                    @x1)
                                                                                   (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                                                    a
                                                                                    b
                                                                                    @x0
                                                                                    @x1)
                                                                                   (FStar.Universe.raise_val
                                                                                    a
                                                                                    b
                                                                                    @x0
                                                                                    (FStar.PCM.__proj__Mkpcm___item__one
                                                                                     a
                                                                                     @x0
                                                                                     (FStar.PCM.__proj__Mkpcm__item__p
                                                                                      a
                                                                                      @x0
                                                                                      @x1)))))
                                                                                 @x10)
                                                                                @x11))))
                                                                            :qid @query.68)))
                                                                         :qid @query.67))))
                                                                     :qid @query.65))))
                                                                 :qid @query.63)))
                                                              :qid @query.62)))
                                                           :qid @query.61)))
                                                        :qid @query.60))))
                                                    :qid @query.58))))
                                                :qid @query.56)))
                                             :qid @query.55)))))
                                        :qid @query.49)))
                                     :qid @query.48))
                                   ;; def=FStar.Universe.PCM.fst(27,6-36,53); use=FStar.Universe.PCM.fst(27,6-36,53)
                                   (forall ((@x10 Term) (@x11 Term) (@x12 Term))
                                    (! (implies
                                      (and
                                       (HasType @x10 (FStar.Universe.raise_t a b @x0))
                                       (HasType @x11 (FStar.Universe.raise_t a b @x0))
                                       (HasType
                                        @x12
                                        (Tm_refine_537739119f03a3dcf573a946ddd55f06
                                         a
                                         b
                                         @x0
                                         @x1
                                         @x10
                                         @x11)))
                                      ;; def=Prims.fst(373,4-373,44); use=FStar.Universe.PCM.fst(27,6-36,53)
                                      (forall ((@x13 Term))
                                       (! (implies
                                         (and
                                          (HasType @x13 (Prims.pure_post U_zero Prims.unit))
                                          ;; def=Prims.fst(409,36-409,97); use=FStar.Universe.PCM.fst(34,30-34,93)
                                          (forall ((@x14 Term))
                                           (! (implies
                                             (and
                                              (or label_28 (HasType @x14 Prims.unit))
                                              ;; def=FStar.PCM.fst(57,7-57,23); use=FStar.Universe.PCM.fst(34,30-34,93)
                                              (or
                                               label_29
                                               ;; def=FStar.PCM.fst(57,7-57,23); use=FStar.Universe.PCM.fst(34,30-34,93)
                                               (Valid
                                                ;; def=FStar.PCM.fst(57,7-57,23); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                     (U_max a b))
                                                    (FStar.Universe.raise_t a b @x0))
                                                   (FStar.PCM.Mkpcm_
                                                    (U_max a b)
                                                    (FStar.Universe.raise_t a b @x0)
                                                    (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                     a
                                                     b
                                                     @x0
                                                     @x1)
                                                    (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                     a
                                                     b
                                                     @x0
                                                     @x1)
                                                    (FStar.Universe.raise_val
                                                     a
                                                     b
                                                     @x0
                                                     (FStar.PCM.__proj__Mkpcm___item__one
                                                      a
                                                      @x0
                                                      (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))))
                                                  @x11)
                                                 @x12)))
                                              ;; def=FStar.PCM.fst(58,7-58,32); use=FStar.Universe.PCM.fst(34,30-34,93)
                                              (or
                                               label_30
                                               ;; def=FStar.PCM.fst(58,7-58,32); use=FStar.Universe.PCM.fst(34,30-34,93)
                                               (Valid
                                                ;; def=FStar.PCM.fst(58,7-58,32); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                     (U_max a b))
                                                    (FStar.Universe.raise_t a b @x0))
                                                   (FStar.PCM.Mkpcm_
                                                    (U_max a b)
                                                    (FStar.Universe.raise_t a b @x0)
                                                    (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                     a
                                                     b
                                                     @x0
                                                     @x1)
                                                    (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                     a
                                                     b
                                                     @x0
                                                     @x1)
                                                    (FStar.Universe.raise_val
                                                     a
                                                     b
                                                     @x0
                                                     (FStar.PCM.__proj__Mkpcm___item__one
                                                      a
                                                      @x0
                                                      (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))))
                                                  @x10)
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                      (U_max a b))
                                                     (FStar.Universe.raise_t a b @x0))
                                                    (FStar.PCM.Mkpcm_
                                                     (U_max a b)
                                                     (FStar.Universe.raise_t a b @x0)
                                                     (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                      a
                                                      b
                                                      @x0
                                                      @x1)
                                                     (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                      a
                                                      b
                                                      @x0
                                                      @x1)
                                                     (FStar.Universe.raise_val
                                                      a
                                                      b
                                                      @x0
                                                      (FStar.PCM.__proj__Mkpcm___item__one
                                                       a
                                                       @x0
                                                       (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))))
                                                   @x11)
                                                  @x12))))
                                              ;; def=FStar.PCM.fst(59,7-59,45); use=FStar.Universe.PCM.fst(34,30-34,93)
                                              (or
                                               label_31
                                               ;; def=FStar.PCM.fst(59,7-59,45); use=FStar.Universe.PCM.fst(34,30-34,93)
                                               (=
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                     (U_max a b))
                                                    (FStar.Universe.raise_t a b @x0))
                                                   (FStar.PCM.Mkpcm_
                                                    (U_max a b)
                                                    (FStar.Universe.raise_t a b @x0)
                                                    (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                     a
                                                     b
                                                     @x0
                                                     @x1)
                                                    (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                     a
                                                     b
                                                     @x0
                                                     @x1)
                                                    (FStar.Universe.raise_val
                                                     a
                                                     b
                                                     @x0
                                                     (FStar.PCM.__proj__Mkpcm___item__one
                                                      a
                                                      @x0
                                                      (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))))
                                                  @x10)
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                      (U_max a b))
                                                     (FStar.Universe.raise_t a b @x0))
                                                    (FStar.PCM.Mkpcm_
                                                     (U_max a b)
                                                     (FStar.Universe.raise_t a b @x0)
                                                     (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                      a
                                                      b
                                                      @x0
                                                      @x1)
                                                     (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                      a
                                                      b
                                                      @x0
                                                      @x1)
                                                     (FStar.Universe.raise_val
                                                      a
                                                      b
                                                      @x0
                                                      (FStar.PCM.__proj__Mkpcm___item__one
                                                       a
                                                       @x0
                                                       (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))))
                                                   @x11)
                                                  @x12))
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                     (U_max a b))
                                                    (FStar.Universe.raise_t a b @x0))
                                                   (FStar.PCM.Mkpcm_
                                                    (U_max a b)
                                                    (FStar.Universe.raise_t a b @x0)
                                                    (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                     a
                                                     b
                                                     @x0
                                                     @x1)
                                                    (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                     a
                                                     b
                                                     @x0
                                                     @x1)
                                                    (FStar.Universe.raise_val
                                                     a
                                                     b
                                                     @x0
                                                     (FStar.PCM.__proj__Mkpcm___item__one
                                                      a
                                                      @x0
                                                      (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))))
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                       (U_max a b))
                                                      (FStar.Universe.raise_t a b @x0))
                                                     (FStar.PCM.Mkpcm_
                                                      (U_max a b)
                                                      (FStar.Universe.raise_t a b @x0)
                                                      (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                       a
                                                       b
                                                       @x0
                                                       @x1)
                                                      (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                       a
                                                       b
                                                       @x0
                                                       @x1)
                                                      (FStar.Universe.raise_val
                                                       a
                                                       b
                                                       @x0
                                                       (FStar.PCM.__proj__Mkpcm___item__one
                                                        a
                                                        @x0
                                                        (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))))
                                                    @x10)
                                                   @x11))
                                                 @x12))))
                                             ;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(34,30-34,93)
                                             (Valid
                                              ;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(34,30-34,93)
                                              (ApplyTT @x13 @x14)))
                                            :pattern
                                             (;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(34,30-34,93)
                                              (Valid
                                               ;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(34,30-34,93)
                                               (ApplyTT @x13 @x14)))
                                            :qid @query.71)))
                                         ;; def=Prims.fst(427,77-427,89); use=FStar.Universe.PCM.fst(34,30-34,93)
                                         (and
                                          ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.Universe.PCM.fst(34,76-34,93)
                                          (or
                                           label_32
                                           ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.Universe.PCM.fst(34,76-34,93)
                                           (Valid
                                            ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.Universe.PCM.fst(34,76-34,93)
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (FStar.PCM.__proj__Mkpcm___item__composable@tok a)
                                                @x0)
                                               (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                              (FStar.Universe.downgrade_val a b @x0 @x10))
                                             (FStar.Universe.downgrade_val a b @x0 @x11))))
                                          ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.Universe.PCM.fst(34,76-34,93)
                                          (or
                                           label_33
                                           ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.Universe.PCM.fst(34,76-34,93)
                                           (Valid
                                            ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.Universe.PCM.fst(34,76-34,93)
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (FStar.PCM.__proj__Mkpcm___item__composable@tok a)
                                                @x0)
                                               (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (FStar.PCM.__proj__Mkpcm___item__op@tok a)
                                                  @x0)
                                                 (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                (FStar.Universe.downgrade_val a b @x0 @x10))
                                               (FStar.Universe.downgrade_val a b @x0 @x11)))
                                             (FStar.Universe.downgrade_val a b @x0 @x12))))
                                          ;; def=Prims.fst(322,2-322,58); use=FStar.Universe.PCM.fst(34,30-34,93)
                                          (forall ((@x14 Term))
                                           (! (implies
                                             (and
                                              (HasType
                                               @x14
                                               (Tm_refine_2fa62d9c352018e6041f25133c123c66
                                                a
                                                b
                                                @x0
                                                @x1
                                                @x10
                                                @x11))
                                              ;; def=Prims.fst(322,26-322,41); use=FStar.Universe.PCM.fst(34,30-34,93)
                                              (= @x14 (FStar.Universe.downgrade_val a b @x0 @x12)))
                                             ;; def=Prims.fst(409,36-409,97); use=FStar.Universe.PCM.fst(34,30-34,93)
                                             (forall ((@x15 Term))
                                              (! (implies
                                                (and
                                                 (HasType @x15 Prims.unit)
                                                 ;; def=FStar.PCM.fst(57,7-57,23); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                 (Valid
                                                  ;; def=FStar.PCM.fst(57,7-57,23); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                       a)
                                                      @x0)
                                                     (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                    (FStar.Universe.downgrade_val a b @x0 @x11))
                                                   (FStar.Universe.downgrade_val a b @x0 @x12)))
                                                 ;; def=FStar.PCM.fst(58,7-58,32); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                 (Valid
                                                  ;; def=FStar.PCM.fst(58,7-58,32); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                       a)
                                                      @x0)
                                                     (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                    (FStar.Universe.downgrade_val a b @x0 @x10))
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (FStar.PCM.__proj__Mkpcm___item__op@tok a)
                                                       @x0)
                                                      (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                     (FStar.Universe.downgrade_val a b @x0 @x11))
                                                    (FStar.Universe.downgrade_val a b @x0 @x12))))
                                                 ;; def=FStar.PCM.fst(59,7-59,45); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                 (=
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (FStar.PCM.__proj__Mkpcm___item__op@tok a)
                                                      @x0)
                                                     (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                    (FStar.Universe.downgrade_val a b @x0 @x10))
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (FStar.PCM.__proj__Mkpcm___item__op@tok a)
                                                       @x0)
                                                      (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                     (FStar.Universe.downgrade_val a b @x0 @x11))
                                                    (FStar.Universe.downgrade_val a b @x0 @x12)))
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (FStar.PCM.__proj__Mkpcm___item__op@tok a)
                                                      @x0)
                                                     (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (FStar.PCM.__proj__Mkpcm___item__op@tok a)
                                                        @x0)
                                                       (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                      (FStar.Universe.downgrade_val a b @x0 @x10))
                                                     (FStar.Universe.downgrade_val a b @x0 @x11)))
                                                   (FStar.Universe.downgrade_val a b @x0 @x12))))
                                                ;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                (Valid
                                                 ;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(34,30-34,93)
                                                 (ApplyTT @x13 @x15)))
                                               :qid @query.73)))
                                            :qid @query.72))))
                                        :qid @query.70)))
                                     :qid @query.69))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(27,6-36,53)
                                   (forall ((@x10 Term))
                                    (! (implies
                                      (and
                                       (HasType
                                        @x10
                                        (FStar.PCM.lem_assoc_r
                                         (U_max a b)
                                         (FStar.Universe.raise_t a b @x0)
                                         (FStar.PCM.Mkpcm_
                                          (U_max a b)
                                          (FStar.Universe.raise_t a b @x0)
                                          (Tm_abs_7c0765b772565feca45f0a55f435abb3 a b @x0 @x1)
                                          (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 a b @x0 @x1)
                                          (FStar.Universe.raise_val
                                           a
                                           b
                                           @x0
                                           (FStar.PCM.__proj__Mkpcm___item__one
                                            a
                                            @x0
                                            (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))))))
                                       ;; def=FStar.PCM.fst(73,2-73,9); use=FStar.Universe.PCM.fst(27,6-36,53)
                                       (= (Tm_abs_2e0d7157fd4a3a2e08940e4ffd7da6ac a b @x0 @x1) @x10))
                                      ;; def=FStar.Universe.PCM.fst(27,6-36,53); use=FStar.Universe.PCM.fst(27,6-36,53)
                                      (forall ((@x11 Term))
                                       (! (implies
                                         (HasType @x11 (FStar.Universe.raise_t a b @x0))
                                         ;; def=Prims.fst(373,4-373,44); use=FStar.Universe.PCM.fst(27,6-36,53)
                                         (forall ((@x12 Term))
                                          (! (implies
                                            (and
                                             (HasType @x12 (Prims.pure_post U_zero Prims.unit))
                                             ;; def=Prims.fst(409,36-409,97); use=FStar.Universe.PCM.fst(35,26-35,53)
                                             (forall ((@x13 Term))
                                              (! (implies
                                                (and
                                                 (or label_34 (HasType @x13 Prims.unit))
                                                 ;; def=FStar.PCM.fst(64,9-64,29); use=FStar.Universe.PCM.fst(35,26-35,53)
                                                 (or
                                                  label_35
                                                  ;; def=FStar.PCM.fst(64,9-64,29); use=FStar.Universe.PCM.fst(35,26-35,53)
                                                  (Valid
                                                   ;; def=FStar.PCM.fst(64,9-64,29); use=FStar.Universe.PCM.fst(35,26-35,53)
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                        (U_max a b))
                                                       (FStar.Universe.raise_t a b @x0))
                                                      (FStar.PCM.Mkpcm_
                                                       (U_max a b)
                                                       (FStar.Universe.raise_t a b @x0)
                                                       (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                        a
                                                        b
                                                        @x0
                                                        @x1)
                                                       (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                        a
                                                        b
                                                        @x0
                                                        @x1)
                                                       (FStar.Universe.raise_val
                                                        a
                                                        b
                                                        @x0
                                                        (FStar.PCM.__proj__Mkpcm___item__one
                                                         a
                                                         @x0
                                                         (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))))
                                                     @x11)
                                                    (FStar.PCM.__proj__Mkpcm___item__one
                                                     (U_max a b)
                                                     (FStar.Universe.raise_t a b @x0)
                                                     (FStar.PCM.Mkpcm_
                                                      (U_max a b)
                                                      (FStar.Universe.raise_t a b @x0)
                                                      (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                       a
                                                       b
                                                       @x0
                                                       @x1)
                                                      (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                       a
                                                       b
                                                       @x0
                                                       @x1)
                                                      (FStar.Universe.raise_val
                                                       a
                                                       b
                                                       @x0
                                                       (FStar.PCM.__proj__Mkpcm___item__one
                                                        a
                                                        @x0
                                                        (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))))))))
                                                 ;; def=FStar.PCM.fst(65,9-65,26); use=FStar.Universe.PCM.fst(35,26-35,53)
                                                 (or
                                                  label_36
                                                  ;; def=FStar.PCM.fst(65,9-65,26); use=FStar.Universe.PCM.fst(35,26-35,53)
                                                  (=
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                        (U_max a b))
                                                       (FStar.Universe.raise_t a b @x0))
                                                      (FStar.PCM.Mkpcm_
                                                       (U_max a b)
                                                       (FStar.Universe.raise_t a b @x0)
                                                       (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                        a
                                                        b
                                                        @x0
                                                        @x1)
                                                       (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                        a
                                                        b
                                                        @x0
                                                        @x1)
                                                       (FStar.Universe.raise_val
                                                        a
                                                        b
                                                        @x0
                                                        (FStar.PCM.__proj__Mkpcm___item__one
                                                         a
                                                         @x0
                                                         (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))))
                                                     @x11)
                                                    (FStar.PCM.__proj__Mkpcm___item__one
                                                     (U_max a b)
                                                     (FStar.Universe.raise_t a b @x0)
                                                     (FStar.PCM.Mkpcm_
                                                      (U_max a b)
                                                      (FStar.Universe.raise_t a b @x0)
                                                      (Tm_abs_7c0765b772565feca45f0a55f435abb3
                                                       a
                                                       b
                                                       @x0
                                                       @x1)
                                                      (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
                                                       a
                                                       b
                                                       @x0
                                                       @x1)
                                                      (FStar.Universe.raise_val
                                                       a
                                                       b
                                                       @x0
                                                       (FStar.PCM.__proj__Mkpcm___item__one
                                                        a
                                                        @x0
                                                        (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))))))
                                                   @x11)))
                                                ;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(35,26-35,53)
                                                (Valid
                                                 ;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(35,26-35,53)
                                                 (ApplyTT @x12 @x13)))
                                               :pattern
                                                (;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(35,26-35,53)
                                                 (Valid
                                                  ;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(35,26-35,53)
                                                  (ApplyTT @x12 @x13)))
                                               :qid @query.77)))
                                            ;; def=Prims.fst(409,36-409,97); use=FStar.Universe.PCM.fst(35,26-35,53)
                                            (forall ((@x13 Term))
                                             (! (implies
                                               (and
                                                (HasType @x13 Prims.unit)
                                                ;; def=FStar.PCM.fst(64,9-64,29); use=FStar.Universe.PCM.fst(35,26-35,53)
                                                (Valid
                                                 ;; def=FStar.PCM.fst(64,9-64,29); use=FStar.Universe.PCM.fst(35,26-35,53)
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                      a)
                                                     @x0)
                                                    (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                   (FStar.Universe.downgrade_val a b @x0 @x11))
                                                  (FStar.PCM.__proj__Mkpcm___item__one
                                                   a
                                                   @x0
                                                   (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))))
                                                ;; def=FStar.PCM.fst(65,9-65,26); use=FStar.Universe.PCM.fst(35,26-35,53)
                                                (=
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (FStar.PCM.__proj__Mkpcm___item__op@tok a)
                                                     @x0)
                                                    (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                   (FStar.Universe.downgrade_val a b @x0 @x11))
                                                  (FStar.PCM.__proj__Mkpcm___item__one
                                                   a
                                                   @x0
                                                   (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))
                                                 (FStar.Universe.downgrade_val a b @x0 @x11)))
                                               ;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(35,26-35,53)
                                               (Valid
                                                ;; def=Prims.fst(409,83-409,96); use=FStar.Universe.PCM.fst(35,26-35,53)
                                                (ApplyTT @x12 @x13)))
                                              :qid @query.78)))
                                           :qid @query.76)))
                                        :qid @query.75)))
                                     :qid @query.74))))
                                 :qid @query.47))))
                             :qid @query.20))))
                         :qid @query.8)))
                      :qid @query.7)))
                   :qid @query.6))))
               :qid @query.4))))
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
(echo "label_36")
(echo "label_35")
(echo "label_34")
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

; QUERY ID: (FStar.Universe.PCM.raise, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.PCM.__proj__Mkpcm__item__is_unit (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__is_unit@tok (Universe) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine@tok (Universe) Term)
(declare-fun FStar.PCM.compatible (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.composable (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.frame_preserving_upd (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.op (Universe Term Term Term Term) Term)
(declare-fun FStar.Universe.PCM.raise (Universe Universe Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Tm_abs_03d8eca5a501b2c3221ba45da1af17f9 (Universe Universe Term Term) Term)
(declare-fun Tm_abs_14840135e2f8d35434cf16d4b456dbbe (Universe Universe Term Term) Term)
(declare-fun Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 (Universe Universe Term Term) Term)
(declare-fun Tm_abs_23e309206fa890d91cf9079cebff065c (Universe Universe Term Term) Term)
(declare-fun Tm_abs_74e8e96b257164d73f9693ca596cf597 (Universe Universe Term Term) Term)
(declare-fun Tm_abs_7c0765b772565feca45f0a55f435abb3 (Universe Universe Term Term) Term)
(declare-fun Tm_abs_8945fc7527f7af458a81da53125eba4a (Universe Universe Term Term) Term)
(declare-fun Tm_abs_a554333e41fe09d0a618a331aa416c78 (Term Universe Term Term Term) Term)
; projectee: pcm a -> _: a -> Prims.prop
(declare-fun Tm_arrow_332060865f066facd747a5d9fce4066e (Universe) Term)
; projectee: pcm a -> lem_is_unit projectee.p
(declare-fun Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530 (Universe) Term)
; x: raise_t a -> y: raise_t a -> prop
(declare-fun Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74 (Universe Universe Term) Term)
; v: a{p.refine v /\ compatible p x v}   -> v_new:     a       { p.refine v_new /\ compatible p y v_new /\         (forall (frame: a{composable p x frame}). {:pattern composable p x frame}             composable p y frame /\ (op p x frame == v ==> op p y frame == v_new)) }
(declare-fun Tm_arrow_e64b5bb03c41d368188b20cb09670a72 (Universe Term Term Term Term) Term)
; x: raise_t a -> y: raise_t a {p.p.composable (downgrade_val x) (downgrade_val y)} -> raise_t a
(declare-fun Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97 (Universe Universe Term Term) Term)
; x: raise_t a -> prop
(declare-fun Tm_arrow_f176e445d5ba7334d2170a4fe66764a0 (Universe Universe Term) Term)
(declare-fun Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a (Universe Universe Term Term Term) Term)
(declare-fun Tm_refine_8157fde0532d9ef693c74298825c2165 (Universe Term Term Term) Term)
(declare-fun Tm_refine_bda0467d3cd9f0c6146626736bff2d1a (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_e4bacacd37ffee86dbfec609a586dee4 (Universe Term Term Term) Term)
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
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_3017e9a4f08275a94882f252ec5b1271))
  :named @kick_partial_app_3017e9a4f08275a94882f252ec5b1271))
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
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_45f9acf51db292350f0f3085d8f81817))
  :named @kick_partial_app_45f9acf51db292350f0f3085d8f81817))
; kick_partial_app
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__comm @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__comm@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__comm @u0 @x1 @x2))
    :qid @kick_partial_app_50d1a8bdba00c3281056e4b86e9b3782))
  :named @kick_partial_app_50d1a8bdba00c3281056e4b86e9b3782))
; kick_partial_app
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__assoc @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__assoc@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc @u0 @x1 @x2))
    :qid @kick_partial_app_6408dfc6285ac11cd00b174b4dba6ea6))
  :named @kick_partial_app_6408dfc6285ac11cd00b174b4dba6ea6))
; kick_partial_app
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__is_unit @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__is_unit@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__is_unit @u0 @x1 @x2))
    :qid @kick_partial_app_6ad55d93038fc70382662091a00d0096))
  :named @kick_partial_app_6ad55d93038fc70382662091a00d0096))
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
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__assoc_r @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__assoc_r@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc_r @u0 @x1 @x2))
    :qid @kick_partial_app_ab1539c88dcaadf75bd54e6f0ce083fb))
  :named @kick_partial_app_ab1539c88dcaadf75bd54e6f0ce083fb))
; kick_partial_app
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_ab6b328dcbde0a9fd36a7bbf8f8cc893))
  :named @kick_partial_app_ab6b328dcbde0a9fd36a7bbf8f8cc893))
; kick_partial_app
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_b19d970db9b790da2e09f603e8cad18e))
  :named @kick_partial_app_b19d970db9b790da2e09f603e8cad18e))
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
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_ec6c5359ab2fc1715c5be51e5068eeaa))
  :named @kick_partial_app_ec6c5359ab2fc1715c5be51e5068eeaa))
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
; interpretation_Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-74,24); use=FStar.PCM.fst(69,5-74,24)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530 @u1))
     (and
      ;; def=FStar.PCM.fst(69,5-74,24); use=FStar.PCM.fst(69,5-74,24)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (FStar.PCM.lem_is_unit @u1 @x2 (FStar.PCM.__proj__Mkpcm__item__p @u1 @x2 @x3))))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(69,5-74,24); use=FStar.PCM.fst(69,5-74,24)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530 @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530))
  :named FStar.PCM_interpretation_Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530))
; interpretation_Tm_arrow_e64b5bb03c41d368188b20cb09670a72
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(154,2-163,54); use=FStar.PCM.fst(154,2-163,54)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e64b5bb03c41d368188b20cb09670a72 @u1 @x2 @x3 @x4 @x5))
     (and
      ;; def=FStar.PCM.fst(154,2-163,54); use=FStar.PCM.fst(154,2-163,54)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Tm_refine_8157fde0532d9ef693c74298825c2165 @u1 @x2 @x3 @x4))
         (HasType
          (ApplyTT @x0 @x6)
          (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a @u1 @x2 @x3 @x5 @x4 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.PCM_interpretation_Tm_arrow_e64b5bb03c41d368188b20cb09670a72.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e64b5bb03c41d368188b20cb09670a72 @u1 @x2 @x3 @x4 @x5)))
    :qid FStar.PCM_interpretation_Tm_arrow_e64b5bb03c41d368188b20cb09670a72))
  :named FStar.PCM_interpretation_Tm_arrow_e64b5bb03c41d368188b20cb09670a72))
; interpretation_Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.Universe.fsti(31,37-31,54); use=FStar.Universe.PCM.fst(28,54-28,67)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74 @u1 @u2 @x3))
     (and
      ;; def=FStar.Universe.fsti(31,37-31,54); use=FStar.Universe.PCM.fst(28,54-28,67)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (FStar.Universe.raise_t @u1 @u2 @x3))
          (HasType @x5 (FStar.Universe.raise_t @u1 @u2 @x3)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Universe.PCM_interpretation_Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74.1))
      (IsTotFun @x0)
      ;; def=FStar.Universe.fsti(31,37-31,54); use=FStar.Universe.PCM.fst(28,54-28,67)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (FStar.Universe.raise_t @u1 @u2 @x3)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Universe.PCM_interpretation_Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74 @u1 @u2 @x3)))
    :qid FStar.Universe.PCM_interpretation_Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74))
  :named FStar.Universe.PCM_interpretation_Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74))
; interpretation_Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.Universe.PCM.fst(28,13-30,37)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97 @u1 @u2 @x3 @x4))
     (and
      ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.Universe.PCM.fst(28,13-30,37)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 (FStar.Universe.raise_t @u1 @u2 @x3))
          (HasType @x6 (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a @u1 @u2 @x3 @x4 @x5)))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) (FStar.Universe.raise_t @u1 @u2 @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.Universe.PCM_interpretation_Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.Universe.PCM.fst(28,13-30,37)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 (FStar.Universe.raise_t @u1 @u2 @x3)) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Universe.PCM_interpretation_Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97 @u1 @u2 @x3 @x4)))
    :qid FStar.Universe.PCM_interpretation_Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97))
  :named FStar.Universe.PCM_interpretation_Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97))
; interpretation_Tm_arrow_f176e445d5ba7334d2170a4fe66764a0
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.Universe.fsti(31,37-31,54); use=FStar.Universe.PCM.fst(27,6-36,53)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f176e445d5ba7334d2170a4fe66764a0 @u1 @u2 @x3))
     (and
      ;; def=FStar.Universe.fsti(31,37-31,54); use=FStar.Universe.PCM.fst(27,6-36,53)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (FStar.Universe.raise_t @u1 @u2 @x3))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Universe.PCM_interpretation_Tm_arrow_f176e445d5ba7334d2170a4fe66764a0.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f176e445d5ba7334d2170a4fe66764a0 @u1 @u2 @x3)))
    :qid FStar.Universe.PCM_interpretation_Tm_arrow_f176e445d5ba7334d2170a4fe66764a0))
  :named FStar.Universe.PCM_interpretation_Tm_arrow_f176e445d5ba7334d2170a4fe66764a0))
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
; Equation for FStar.PCM.frame_preserving_upd
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(153,5-153,25); use=FStar.PCM.fst(153,5-153,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.frame_preserving_upd @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_e64b5bb03c41d368188b20cb09670a72 @u0 @x1 @x2 @x3 @x4))
    :pattern ((FStar.PCM.frame_preserving_upd @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.frame_preserving_upd))
  :named equation_FStar.PCM.frame_preserving_upd))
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
; Equation for FStar.Universe.PCM.raise
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.Universe.PCM.fst(24,4-24,9); use=FStar.Universe.PCM.fst(24,4-24,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Universe.PCM.raise @u0 @u1 @x2 @x3)
     (FStar.PCM.Mkpcm
      (U_max @u1 @u0)
      (FStar.Universe.raise_t @u0 @u1 @x2)
      (FStar.PCM.Mkpcm_
       (U_max @u1 @u0)
       (FStar.Universe.raise_t @u0 @u1 @x2)
       (Tm_abs_7c0765b772565feca45f0a55f435abb3 @u0 @u1 @x2 @x3)
       (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 @u0 @u1 @x2 @x3)
       (FStar.Universe.raise_val
        @u0
        @u1
        @x2
        (FStar.PCM.__proj__Mkpcm___item__one @u0 @x2 (FStar.PCM.__proj__Mkpcm__item__p @u0 @x2 @x3))))
      (Tm_abs_8945fc7527f7af458a81da53125eba4a @u0 @u1 @x2 @x3)
      (Tm_abs_03d8eca5a501b2c3221ba45da1af17f9 @u0 @u1 @x2 @x3)
      (Tm_abs_14840135e2f8d35434cf16d4b456dbbe @u0 @u1 @x2 @x3)
      (Tm_abs_74e8e96b257164d73f9693ca596cf597 @u0 @u1 @x2 @x3)
      (Tm_abs_23e309206fa890d91cf9079cebff065c @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Universe.PCM.raise @u0 @u1 @x2 @x3))
    :qid equation_FStar.Universe.PCM.raise))
  :named equation_FStar.Universe.PCM.raise))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(74,2-74,9); use=FStar.PCM.fst(74,2-74,9)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm__item__is_unit@tok @u0)
     (Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530 @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__is_unit@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm__item__is_unit))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm__item__is_unit))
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
; haseq for Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.Universe.PCM.fst(28,13-30,37)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Universe.raise_t @u0 @u1 @x2))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u0 @u1) (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_16a8b0ba0d993f35b4e8a336de0a703a))
  :named haseqTm_refine_16a8b0ba0d993f35b4e8a336de0a703a))
; haseq for Tm_refine_8157fde0532d9ef693c74298825c2165
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_8157fde0532d9ef693c74298825c2165 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_8157fde0532d9ef693c74298825c2165 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_8157fde0532d9ef693c74298825c2165))
  :named haseqTm_refine_8157fde0532d9ef693c74298825c2165))
; haseq for Tm_refine_bda0467d3cd9f0c6146626736bff2d1a
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.PCM.fst(158,2-163,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_bda0467d3cd9f0c6146626736bff2d1a))
  :named haseqTm_refine_bda0467d3cd9f0c6146626736bff2d1a))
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
; interpretation_Tm_abs_03d8eca5a501b2c3221ba45da1af17f9
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.Universe.PCM.fst(33,28-33,89); use=FStar.Universe.PCM.fst(33,28-33,89)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_03d8eca5a501b2c3221ba45da1af17f9 @u3 @u4 @x5 @x6) @x0) @x1)
      @x2)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__assoc@tok @u3) @x5) @x6)
        (FStar.Universe.downgrade_val @u3 @u4 @x5 @x0))
       (FStar.Universe.downgrade_val @u3 @u4 @x5 @x1))
      (FStar.Universe.downgrade_val @u3 @u4 @x5 @x2)))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_03d8eca5a501b2c3221ba45da1af17f9 @u3 @u4 @x5 @x6) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_03d8eca5a501b2c3221ba45da1af17f9))
  :named interpretation_Tm_abs_03d8eca5a501b2c3221ba45da1af17f9))
; interpretation_Tm_abs_14840135e2f8d35434cf16d4b456dbbe
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.Universe.PCM.fst(34,30-34,93); use=FStar.Universe.PCM.fst(34,30-34,93)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_14840135e2f8d35434cf16d4b456dbbe @u3 @u4 @x5 @x6) @x0) @x1)
      @x2)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__assoc_r@tok @u3) @x5) @x6)
        (FStar.Universe.downgrade_val @u3 @u4 @x5 @x0))
       (FStar.Universe.downgrade_val @u3 @u4 @x5 @x1))
      (FStar.Universe.downgrade_val @u3 @u4 @x5 @x2)))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_14840135e2f8d35434cf16d4b456dbbe @u3 @u4 @x5 @x6) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_14840135e2f8d35434cf16d4b456dbbe))
  :named interpretation_Tm_abs_14840135e2f8d35434cf16d4b456dbbe))
; interpretation_Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.Universe.PCM.fst(29,30-29,84); use=FStar.Universe.PCM.fst(29,30-29,84)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 @u2 @u3 @x4 @x5) @x0) @x1)
     (FStar.Universe.raise_val
      @u2
      @u3
      @x4
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x4)
         (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5))
        (FStar.Universe.downgrade_val @u2 @u3 @x4 @x0))
       (FStar.Universe.downgrade_val @u2 @u3 @x4 @x1))))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 @u2 @u3 @x4 @x5) @x0) @x1))
    :qid interpretation_Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97))
  :named interpretation_Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97))
; interpretation_Tm_abs_23e309206fa890d91cf9079cebff065c
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.Universe.PCM.fst(36,25-36,51); use=FStar.Universe.PCM.fst(36,25-36,51)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_23e309206fa890d91cf9079cebff065c @u1 @u2 @x3 @x4) @x0)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u1) @x3) @x4)
      (FStar.Universe.downgrade_val @u1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_23e309206fa890d91cf9079cebff065c @u1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_23e309206fa890d91cf9079cebff065c))
  :named interpretation_Tm_abs_23e309206fa890d91cf9079cebff065c))
; interpretation_Tm_abs_74e8e96b257164d73f9693ca596cf597
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.Universe.PCM.fst(35,26-35,53); use=FStar.Universe.PCM.fst(35,26-35,53)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_74e8e96b257164d73f9693ca596cf597 @u1 @u2 @x3 @x4) @x0)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__is_unit@tok @u1) @x3) @x4)
      (FStar.Universe.downgrade_val @u1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_74e8e96b257164d73f9693ca596cf597 @u1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_74e8e96b257164d73f9693ca596cf597))
  :named interpretation_Tm_abs_74e8e96b257164d73f9693ca596cf597))
; interpretation_Tm_abs_7c0765b772565feca45f0a55f435abb3
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(28,38-28,88)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_7c0765b772565feca45f0a55f435abb3 @u2 @u3 @x4 @x5) @x0) @x1)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x4)
        (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5))
       (FStar.Universe.downgrade_val @u2 @u3 @x4 @x0))
      (FStar.Universe.downgrade_val @u2 @u3 @x4 @x1)))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_7c0765b772565feca45f0a55f435abb3 @u2 @u3 @x4 @x5) @x0) @x1))
    :qid interpretation_Tm_abs_7c0765b772565feca45f0a55f435abb3))
  :named interpretation_Tm_abs_7c0765b772565feca45f0a55f435abb3))
; interpretation_Tm_abs_8945fc7527f7af458a81da53125eba4a
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.Universe.PCM.fst(32,25-32,67); use=FStar.Universe.PCM.fst(32,25-32,67)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_8945fc7527f7af458a81da53125eba4a @u2 @u3 @x4 @x5) @x0) @x1)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__comm@tok @u2) @x4) @x5)
       (FStar.Universe.downgrade_val @u2 @u3 @x4 @x0))
      (FStar.Universe.downgrade_val @u2 @u3 @x4 @x1)))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_8945fc7527f7af458a81da53125eba4a @u2 @u3 @x4 @x5) @x0) @x1))
    :qid interpretation_Tm_abs_8945fc7527f7af458a81da53125eba4a))
  :named interpretation_Tm_abs_8945fc7527f7af458a81da53125eba4a))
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
; kinding_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
; kinding_Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-74,24); use=FStar.PCM.fst(69,5-74,24)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530))
  :named kinding_Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530))
; kinding_Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.Universe.fsti(31,37-31,54); use=FStar.Universe.PCM.fst(28,54-28,67)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74 @u0 @u1 @x2) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74 @u0 @u1 @x2) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74))
  :named kinding_Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74))
; kinding_Tm_arrow_e64b5bb03c41d368188b20cb09670a72
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(154,2-163,54); use=FStar.PCM.fst(154,2-163,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_e64b5bb03c41d368188b20cb09670a72 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_arrow_e64b5bb03c41d368188b20cb09670a72 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid kinding_Tm_arrow_e64b5bb03c41d368188b20cb09670a72))
  :named kinding_Tm_arrow_e64b5bb03c41d368188b20cb09670a72))
; kinding_Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.Universe.PCM.fst(28,13-30,37)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97 @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97 @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97))
  :named kinding_Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97))
; kinding_Tm_arrow_f176e445d5ba7334d2170a4fe66764a0
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.Universe.fsti(31,37-31,54); use=FStar.Universe.PCM.fst(27,6-36,53)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_f176e445d5ba7334d2170a4fe66764a0 @u0 @u1 @x2) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_f176e445d5ba7334d2170a4fe66764a0 @u0 @u1 @x2) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_f176e445d5ba7334d2170a4fe66764a0))
  :named kinding_Tm_arrow_f176e445d5ba7334d2170a4fe66764a0))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(74,2-74,9); use=FStar.PCM.fst(74,2-74,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__is_unit @u0 @x1 @x2) (FStar.PCM.Mkpcm_@is_unit @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__is_unit @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@is_unit))
  :named proj_equation_FStar.PCM.Mkpcm_@is_unit))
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
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.Universe.PCM.fst(28,13-30,37)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Universe.raise_t @u2 @u3 @x4))
      ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(28,38-28,88)
      (Valid
       ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(28,38-28,88)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x4)
          (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5))
         (FStar.Universe.downgrade_val @u2 @u3 @x4 @x6))
        (FStar.Universe.downgrade_val @u2 @u3 @x4 @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a))
  :named refinement_interpretation_Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8157fde0532d9ef693c74298825c2165 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(155,4-155,14)
      (Valid
       ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(155,4-155,14)
       (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x3) @x4) @x1))
      ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(156,4-156,20)
      (Valid
       ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(156,4-156,20)
       (FStar.PCM.compatible @u2 @x3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8157fde0532d9ef693c74298825c2165 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_8157fde0532d9ef693c74298825c2165))
  :named refinement_interpretation_Tm_refine_8157fde0532d9ef693c74298825c2165))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.PCM.fst(158,2-163,54)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(159,4-159,18)
      (Valid
       ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(159,4-159,18)
       (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x3) @x4) @x1))
      ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(160,4-160,24)
      (Valid
       ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(160,4-160,24)
       (FStar.PCM.compatible @u2 @x3 @x4 @x5 @x1))
      ;; def=FStar.PCM.fst(161,4-163,53); use=FStar.PCM.fst(161,4-163,53)
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u2 @x3 @x4 @x6))
         ;; def=FStar.PCM.fst(162,7-163,52); use=FStar.PCM.fst(162,7-163,52)
         (and
          ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(162,7-162,27)
          (Valid
           ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(162,7-162,27)
           (FStar.PCM.composable @u2 @x3 @x4 @x5 @x8))
          ;; def=FStar.PCM.fst(163,7-163,52); use=FStar.PCM.fst(163,7-163,52)
          (implies
           ;; def=FStar.PCM.fst(163,8-163,25); use=FStar.PCM.fst(163,8-163,25)
           (= (FStar.PCM.op @u2 @x3 @x4 @x6 @x8) @x7)
           ;; def=FStar.PCM.fst(163,30-163,51); use=FStar.PCM.fst(163,30-163,51)
           (= (FStar.PCM.op @u2 @x3 @x4 @x5 @x8) @x1))))
        :pattern ((FStar.PCM.composable @u2 @x3 @x4 @x6 @x8))
        :qid refinement_interpretation_Tm_refine_bda0467d3cd9f0c6146626736bff2d1a.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_bda0467d3cd9f0c6146626736bff2d1a))
  :named refinement_interpretation_Tm_refine_bda0467d3cd9f0c6146626736bff2d1a))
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
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.Universe.PCM.fst(28,13-30,37)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a @u0 @u1 @x2 @x3 @x4)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a @u0 @u1 @x2 @x3 @x4)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a))
  :named refinement_kinding_Tm_refine_16a8b0ba0d993f35b4e8a336de0a703a))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_8157fde0532d9ef693c74298825c2165 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_8157fde0532d9ef693c74298825c2165 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_8157fde0532d9ef693c74298825c2165))
  :named refinement_kinding_Tm_refine_8157fde0532d9ef693c74298825c2165))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.PCM.fst(158,2-163,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_bda0467d3cd9f0c6146626736bff2d1a))
  :named refinement_kinding_Tm_refine_bda0467d3cd9f0c6146626736bff2d1a))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(74,2-74,9); use=FStar.PCM.fst(74,2-74,9)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(74,2-74,9); use=FStar.PCM.fst(74,2-74,9)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__is_unit@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm__item__is_unit @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__is_unit@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm__item__is_unit @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__is_unit.1))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__is_unit@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__is_unit))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm__item__is_unit))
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
; tot_fun_Tm_abs_03d8eca5a501b2c3221ba45da1af17f9
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.Universe.PCM.fst(33,28-33,89); use=FStar.Universe.PCM.fst(33,28-33,89)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (and
     (IsTotFun (Tm_abs_03d8eca5a501b2c3221ba45da1af17f9 @u0 @u1 @x2 @x3))
     ;; def=FStar.Universe.PCM.fst(33,28-33,89); use=FStar.Universe.PCM.fst(33,28-33,89)
     (forall ((@x4 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_03d8eca5a501b2c3221ba45da1af17f9 @u0 @u1 @x2 @x3) @x4))
       :pattern ((ApplyTT (Tm_abs_03d8eca5a501b2c3221ba45da1af17f9 @u0 @u1 @x2 @x3) @x4))
       :qid tot_fun_Tm_abs_03d8eca5a501b2c3221ba45da1af17f9.1)))
    :pattern ((Tm_abs_03d8eca5a501b2c3221ba45da1af17f9 @u0 @u1 @x2 @x3))
    :qid tot_fun_Tm_abs_03d8eca5a501b2c3221ba45da1af17f9))
  :named tot_fun_Tm_abs_03d8eca5a501b2c3221ba45da1af17f9))
; tot_fun_Tm_abs_14840135e2f8d35434cf16d4b456dbbe
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.Universe.PCM.fst(34,30-34,93); use=FStar.Universe.PCM.fst(34,30-34,93)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (and
     (IsTotFun (Tm_abs_14840135e2f8d35434cf16d4b456dbbe @u0 @u1 @x2 @x3))
     ;; def=FStar.Universe.PCM.fst(34,30-34,93); use=FStar.Universe.PCM.fst(34,30-34,93)
     (forall ((@x4 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_14840135e2f8d35434cf16d4b456dbbe @u0 @u1 @x2 @x3) @x4))
       :pattern ((ApplyTT (Tm_abs_14840135e2f8d35434cf16d4b456dbbe @u0 @u1 @x2 @x3) @x4))
       :qid tot_fun_Tm_abs_14840135e2f8d35434cf16d4b456dbbe.1)))
    :pattern ((Tm_abs_14840135e2f8d35434cf16d4b456dbbe @u0 @u1 @x2 @x3))
    :qid tot_fun_Tm_abs_14840135e2f8d35434cf16d4b456dbbe))
  :named tot_fun_Tm_abs_14840135e2f8d35434cf16d4b456dbbe))
; tot_fun_Tm_abs_8945fc7527f7af458a81da53125eba4a
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.Universe.PCM.fst(32,25-32,67); use=FStar.Universe.PCM.fst(32,25-32,67)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (IsTotFun (Tm_abs_8945fc7527f7af458a81da53125eba4a @u0 @u1 @x2 @x3))
    :pattern ((Tm_abs_8945fc7527f7af458a81da53125eba4a @u0 @u1 @x2 @x3))
    :qid tot_fun_Tm_abs_8945fc7527f7af458a81da53125eba4a))
  :named tot_fun_Tm_abs_8945fc7527f7af458a81da53125eba4a))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(74,2-74,9); use=FStar.PCM.fst(74,2-74,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType
      (FStar.PCM.__proj__Mkpcm__item__is_unit @u0 @x1 @x2)
      (FStar.PCM.lem_is_unit @u0 @x1 (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__is_unit @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__is_unit))
  :named typing_FStar.PCM.__proj__Mkpcm__item__is_unit))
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
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(153,5-153,25); use=FStar.PCM.fst(153,5-153,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.PCM.frame_preserving_upd @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :pattern ((FStar.PCM.frame_preserving_upd @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.frame_preserving_upd))
  :named typing_FStar.PCM.frame_preserving_upd))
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
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.Universe.PCM.fst(24,4-24,9); use=FStar.Universe.PCM.fst(24,4-24,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (FStar.PCM.pcm @u0 @x2)))
     (HasType
      (FStar.Universe.PCM.raise @u0 @u1 @x2 @x3)
      (FStar.PCM.pcm (U_max @u1 @u0) (FStar.Universe.raise_t @u0 @u1 @x2))))
    :pattern ((FStar.Universe.PCM.raise @u0 @u1 @x2 @x3))
    :qid typing_FStar.Universe.PCM.raise))
  :named typing_FStar.Universe.PCM.raise))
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
; typing_Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.Universe.PCM.fst(29,30-29,84); use=FStar.Universe.PCM.fst(29,30-29,84)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 @u0 @u1 @x2 @x3)
     (Tm_arrow_ebaa976d1f0512ba5575f36f8051ac97 @u0 @u1 @x2 @x3))
    :pattern ((Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97 @u0 @u1 @x2 @x3))
    :qid typing_Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97))
  :named typing_Tm_abs_1f04c1f014e81fdcb95e8c1bebc46d97))
; typing_Tm_abs_23e309206fa890d91cf9079cebff065c
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.Universe.PCM.fst(36,25-36,51); use=FStar.Universe.PCM.fst(36,25-36,51)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_23e309206fa890d91cf9079cebff065c @u0 @u1 @x2 @x3)
     (Tm_arrow_f176e445d5ba7334d2170a4fe66764a0 @u0 @u1 @x2))
    :pattern ((Tm_abs_23e309206fa890d91cf9079cebff065c @u0 @u1 @x2 @x3))
    :qid typing_Tm_abs_23e309206fa890d91cf9079cebff065c))
  :named typing_Tm_abs_23e309206fa890d91cf9079cebff065c))
; typing_Tm_abs_7c0765b772565feca45f0a55f435abb3
;;; Fact-ids: Name FStar.Universe.PCM.raise; Namespace FStar.Universe.PCM
(assert
 (! ;; def=FStar.Universe.PCM.fst(28,38-28,88); use=FStar.Universe.PCM.fst(28,38-28,88)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_7c0765b772565feca45f0a55f435abb3 @u0 @u1 @x2 @x3)
     (Tm_arrow_d6dfa92f0f5228411be5d21f53cc9c74 @u0 @u1 @x2))
    :pattern ((Tm_abs_7c0765b772565feca45f0a55f435abb3 @u0 @u1 @x2 @x3))
    :qid typing_Tm_abs_7c0765b772565feca45f0a55f435abb3))
  :named typing_Tm_abs_7c0765b772565feca45f0a55f435abb3))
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
; universe local constant
(declare-fun b () Universe)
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
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_3a22f5cf96e9bee8d30594ac58fd6671))
  :named @kick_partial_app_3a22f5cf96e9bee8d30594ac58fd6671))
(declare-fun Tm_refine_9f151096c0324d67824313a709b6b8fc (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.Universe.PCM.fst(41,4-46,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_9f151096c0324d67824313a709b6b8fc @u0 @u1 @x2 @x3 @x4)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_9f151096c0324d67824313a709b6b8fc @u0 @u1 @x2 @x3 @x4)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_9f151096c0324d67824313a709b6b8fc))
  :named refinement_kinding_Tm_refine_9f151096c0324d67824313a709b6b8fc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.Universe.PCM.fst(41,4-46,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9f151096c0324d67824313a709b6b8fc @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Universe.raise_t @u2 @u3 @x4))
      ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.Universe.PCM.fst(41,4-46,11)
      (Valid
       ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.Universe.PCM.fst(41,4-46,11)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.PCM.__proj__Mkpcm__item__refine@tok (U_max @u2 @u3))
          (FStar.Universe.raise_t @u2 @u3 @x4))
         (FStar.Universe.PCM.raise @u2 @u3 @x4 @x5))
        @x1))
      ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.Universe.PCM.fst(41,4-46,11)
      (Valid
       ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.Universe.PCM.fst(41,4-46,11)
       (FStar.PCM.compatible
        (U_max @u2 @u3)
        (FStar.Universe.raise_t @u2 @u3 @x4)
        (FStar.Universe.PCM.raise @u2 @u3 @x4 @x5)
        (FStar.Universe.raise_val @u2 @u3 @x4 @x6)
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_9f151096c0324d67824313a709b6b8fc @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_9f151096c0324d67824313a709b6b8fc))
  :named refinement_interpretation_Tm_refine_9f151096c0324d67824313a709b6b8fc))
; haseq for Tm_refine_9f151096c0324d67824313a709b6b8fc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.Universe.PCM.fst(41,4-46,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_refine_9f151096c0324d67824313a709b6b8fc @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Universe.raise_t @u0 @u1 @x2))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u0 @u1) (Tm_refine_9f151096c0324d67824313a709b6b8fc @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_9f151096c0324d67824313a709b6b8fc))
  :named haseqTm_refine_9f151096c0324d67824313a709b6b8fc))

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





(declare-fun
 Tm_refine_225a9cc0548f9b587ee2b45423e65120
 (Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.Universe.PCM.fst(41,12-46,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_225a9cc0548f9b587ee2b45423e65120 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type @u0))
    :pattern
     ((HasType
       (Tm_refine_225a9cc0548f9b587ee2b45423e65120 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_225a9cc0548f9b587ee2b45423e65120))
  :named refinement_kinding_Tm_refine_225a9cc0548f9b587ee2b45423e65120))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.Universe.PCM.fst(41,12-46,11)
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
     (HasTypeFuel @u0 @x1 (Tm_refine_225a9cc0548f9b587ee2b45423e65120 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.Universe.PCM.fst(41,12-46,11)
      (Valid
       ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.Universe.PCM.fst(41,12-46,11)
       (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x4) @x5) @x1))
      ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.Universe.PCM.fst(41,12-46,11)
      (Valid
       ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.Universe.PCM.fst(41,12-46,11)
       (FStar.PCM.compatible @u2 @x4 @x5 @x6 @x1))
      ;; def=FStar.PCM.fst(161,4-163,53); use=FStar.Universe.PCM.fst(41,12-46,11)
      (forall ((@x9 Term))
       (! (implies
         (HasType @x9 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u2 @x4 @x5 @x7))
         ;; def=FStar.PCM.fst(162,7-163,52); use=FStar.Universe.PCM.fst(41,12-46,11)
         (and
          ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.Universe.PCM.fst(41,12-46,11)
          (Valid
           ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.Universe.PCM.fst(41,12-46,11)
           (FStar.PCM.composable @u2 @x4 @x5 @x6 @x9))
          ;; def=FStar.PCM.fst(163,7-163,52); use=FStar.Universe.PCM.fst(41,12-46,11)
          (implies
           ;; def=FStar.PCM.fst(163,8-163,25); use=FStar.Universe.PCM.fst(41,12-46,11)
           (= (FStar.PCM.op @u2 @x4 @x5 @x7 @x9) (FStar.Universe.downgrade_val @u2 @u3 @x4 @x8))
           ;; def=FStar.PCM.fst(163,30-163,51); use=FStar.Universe.PCM.fst(41,12-46,11)
           (= (FStar.PCM.op @u2 @x4 @x5 @x6 @x9) @x1))))
        :pattern ((FStar.PCM.composable @u2 @x4 @x5 @x7 @x9))
        :qid refinement_interpretation_Tm_refine_225a9cc0548f9b587ee2b45423e65120.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_225a9cc0548f9b587ee2b45423e65120 @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_225a9cc0548f9b587ee2b45423e65120))
  :named refinement_interpretation_Tm_refine_225a9cc0548f9b587ee2b45423e65120))
; haseq for Tm_refine_225a9cc0548f9b587ee2b45423e65120
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.Universe.PCM.fst(41,12-46,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq @u0 (Tm_refine_225a9cc0548f9b587ee2b45423e65120 @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern
     ((Valid
       (Prims.hasEq @u0 (Tm_refine_225a9cc0548f9b587ee2b45423e65120 @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_225a9cc0548f9b587ee2b45423e65120))
  :named haseqTm_refine_225a9cc0548f9b587ee2b45423e65120))

(declare-fun Tm_refine_1312f62af5c75853074dace230310901 (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=FStar.Universe.PCM.fst(46,6-46,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_1312f62af5c75853074dace230310901 @u0 @u1 @x2 @x3 @x4)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_1312f62af5c75853074dace230310901 @u0 @u1 @x2 @x3 @x4)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_1312f62af5c75853074dace230310901))
  :named refinement_kinding_Tm_refine_1312f62af5c75853074dace230310901))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=FStar.Universe.PCM.fst(46,6-46,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1312f62af5c75853074dace230310901 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Universe.raise_t @u2 @u3 @x4))
      ;; def=FStar.PCM.fst(161,21-161,41); use=FStar.Universe.PCM.fst(46,6-46,11)
      (Valid
       ;; def=FStar.PCM.fst(161,21-161,41); use=FStar.Universe.PCM.fst(46,6-46,11)
       (FStar.PCM.composable
        (U_max @u2 @u3)
        (FStar.Universe.raise_t @u2 @u3 @x4)
        (FStar.Universe.PCM.raise @u2 @u3 @x4 @x5)
        (FStar.Universe.raise_val @u2 @u3 @x4 @x6)
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_1312f62af5c75853074dace230310901 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_1312f62af5c75853074dace230310901))
  :named refinement_interpretation_Tm_refine_1312f62af5c75853074dace230310901))
; haseq for Tm_refine_1312f62af5c75853074dace230310901
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=FStar.Universe.PCM.fst(46,6-46,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_refine_1312f62af5c75853074dace230310901 @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Universe.raise_t @u0 @u1 @x2))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u0 @u1) (Tm_refine_1312f62af5c75853074dace230310901 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_1312f62af5c75853074dace230310901))
  :named haseqTm_refine_1312f62af5c75853074dace230310901))
; Encoding query formula : forall (a: Type) (p: FStar.PCM.pcm a) (x: a) (y: a) (f: FStar.PCM.frame_preserving_upd p x y).
;   (* - Could not prove post-condition *)
;   forall (v:
;     FStar.Universe.raise_t a
;       { (FStar.Universe.PCM.raise p).refine v /\
;         FStar.PCM.compatible (FStar.Universe.PCM.raise p) (FStar.Universe.raise_val x) v }).
;     (* - Could not prove post-condition *)
;     (forall (v_new: a).
;         p.refine v_new /\ FStar.PCM.compatible p y v_new ==>
;         (forall (frame: a{FStar.PCM.composable p x frame}).
;             FStar.PCM.composable p y frame ==>
;             FStar.PCM.op p x frame == FStar.Universe.downgrade_val v ==>
;             FStar.PCM.composable p x frame ==> FStar.PCM.composable p y frame)) /\
;     p.refine (FStar.Universe.downgrade_val v) /\
;     FStar.PCM.compatible p x (FStar.Universe.downgrade_val v) /\
;     (forall (return_val: v: a{p.refine v /\ FStar.PCM.compatible p x v}).
;         return_val == FStar.Universe.downgrade_val v ==>
;         (forall (any_result:
;             v_new:
;             a
;               { p.refine v_new /\ FStar.PCM.compatible p y v_new /\
;                 (forall (frame: a{FStar.PCM.composable p x frame}).
;                     {:pattern FStar.PCM.composable p x frame}
;                     FStar.PCM.composable p y frame /\
;                     (FStar.PCM.op p x frame == FStar.Universe.downgrade_val v ==>
;                       FStar.PCM.op p y frame == v_new)) }).
;             f (FStar.Universe.downgrade_val v) == any_result ==>
;             (forall (b: FStar.Universe.raise_t a).
;                 FStar.Universe.raise_val any_result == b ==>
;                 (forall (frame: a).
;                     FStar.PCM.composable p y frame ==>
;                     FStar.PCM.composable (FStar.Universe.PCM.raise p)
;                       (FStar.Universe.raise_val y)
;                       (FStar.Universe.raise_val frame)) /\
;                 (forall (pure_result: Prims.unit).
;                     (forall (frame: a).
;                         FStar.PCM.composable p y frame ==>
;                         FStar.PCM.composable (FStar.Universe.PCM.raise p)
;                           (FStar.Universe.raise_val y)
;                           (FStar.Universe.raise_val frame)) ==>
;                     (forall (frame: FStar.Universe.raise_t a).
;                         FStar.PCM.composable (FStar.Universe.PCM.raise p)
;                           (FStar.Universe.raise_val x)
;                           frame ==>
;                         FStar.PCM.composable p x (FStar.Universe.downgrade_val frame)) /\
;                     (forall (pure_result: Prims.unit).
;                         (forall (frame: FStar.Universe.raise_t a).
;                             FStar.PCM.composable (FStar.Universe.PCM.raise p)
;                               (FStar.Universe.raise_val x)
;                               frame ==>
;                             FStar.PCM.composable p x (FStar.Universe.downgrade_val frame)) ==>
;                         (FStar.Universe.PCM.raise p).refine b /\
;                         FStar.PCM.compatible (FStar.Universe.PCM.raise p)
;                           (FStar.Universe.raise_val y)
;                           b /\
;                         (forall (frame:
;                             FStar.Universe.raise_t a
;                               { FStar.PCM.composable (FStar.Universe.PCM.raise p)
;                                   (FStar.Universe.raise_val x)
;                                   frame }).
;                             {:pattern
; 
;                               FStar.PCM.composable (FStar.Universe.PCM.raise p)
;                                 (FStar.Universe.raise_val x)
;                                 frame}
;                             FStar.PCM.composable (FStar.Universe.PCM.raise p)
;                               (FStar.Universe.raise_val y)
;                               frame /\
;                             (FStar.PCM.op (FStar.Universe.PCM.raise p)
;                                 (FStar.Universe.raise_val x)
;                                 frame ==
;                               v ==>
;                               FStar.PCM.op (FStar.Universe.PCM.raise p)
;                                 (FStar.Universe.raise_val y)
;                                 frame ==
;                               b)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let raise_frame_preserving_upd’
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
       (HasType @x1 (FStar.PCM.pcm a @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (FStar.PCM.frame_preserving_upd a @x0 @x1 @x2 @x3)))
      ;; def=FStar.Universe.PCM.fst(41,4-46,11); use=FStar.Universe.PCM.fst(41,4-46,11)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_9f151096c0324d67824313a709b6b8fc a b @x0 @x1 @x2))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Universe.PCM.fst(41,12-46,11)
         (and
          ;; def=FStar.Universe.PCM.fst(41,12-46,11); use=FStar.Universe.PCM.fst(41,12-46,11)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 @x0)
              ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.Universe.PCM.fst(41,12-46,11)
              (Valid
               ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.Universe.PCM.fst(41,12-46,11)
               (ApplyTT
                (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x1)
                @x6))
              ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.Universe.PCM.fst(41,12-46,11)
              (Valid
               ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.Universe.PCM.fst(41,12-46,11)
               (FStar.PCM.compatible a @x0 @x1 @x3 @x6)))
             ;; def=FStar.PCM.fst(159,4-163,53); use=FStar.Universe.PCM.fst(41,12-46,11)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 a @x0 @x1 @x2))
                 ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.Universe.PCM.fst(41,12-46,11)
                 (Valid
                  ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.Universe.PCM.fst(41,12-46,11)
                  (FStar.PCM.composable a @x0 @x1 @x3 @x7))
                 ;; def=FStar.PCM.fst(163,8-163,25); use=FStar.Universe.PCM.fst(41,12-46,11)
                 (= (FStar.PCM.op a @x0 @x1 @x2 @x7) (FStar.Universe.downgrade_val a b @x0 @x5))
                 ;; def=FStar.PCM.fst(161,21-161,41); use=FStar.Universe.PCM.fst(41,12-46,11)
                 (Valid
                  ;; def=FStar.PCM.fst(161,21-161,41); use=FStar.Universe.PCM.fst(41,12-46,11)
                  (FStar.PCM.composable a @x0 @x1 @x2 @x7)))
                ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(163,37-163,42)
                (or
                 label_1
                 ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.Universe.PCM.fst(41,12-46,11)
                 (Valid
                  ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.Universe.PCM.fst(41,12-46,11)
                  (FStar.PCM.composable a @x0 @x1 @x3 @x7))))
               :qid @query.3)))
            :qid @query.2))
          ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.Universe.PCM.fst(42,16-42,33)
          (or
           label_2
           ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.Universe.PCM.fst(42,16-42,33)
           (Valid
            ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.Universe.PCM.fst(42,16-42,33)
            (ApplyTT
             (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x1)
             (FStar.Universe.downgrade_val a b @x0 @x5))))
          ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.Universe.PCM.fst(42,16-42,33)
          (or
           label_3
           ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.Universe.PCM.fst(42,16-42,33)
           (Valid
            ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.Universe.PCM.fst(42,16-42,33)
            (FStar.PCM.compatible a @x0 @x1 @x2 (FStar.Universe.downgrade_val a b @x0 @x5))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Universe.PCM.fst(41,12-46,11)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (Tm_refine_8157fde0532d9ef693c74298825c2165 a @x0 @x1 @x2))
              ;; def=Prims.fst(322,26-322,41); use=FStar.Universe.PCM.fst(41,12-46,11)
              (= @x6 (FStar.Universe.downgrade_val a b @x0 @x5)))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Universe.PCM.fst(41,12-46,11)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (Tm_refine_225a9cc0548f9b587ee2b45423e65120 a b @x0 @x1 @x3 @x2 @x5))
                 ;; def=FStar.Universe.PCM.fst(42,10-42,33); use=FStar.Universe.PCM.fst(42,10-42,33)
                 (= (ApplyTT @x4 (FStar.Universe.downgrade_val a b @x0 @x5)) @x7))
                ;; def=Prims.fst(381,28-381,49); use=FStar.Universe.PCM.fst(41,12-46,11)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType @x8 (FStar.Universe.raise_t a b @x0))
                    ;; def=FStar.Universe.PCM.fst(43,10-43,37); use=FStar.Universe.PCM.fst(43,10-43,37)
                    (= (FStar.Universe.raise_val a b @x0 @x7) @x8))
                   ;; def=Prims.fst(409,29-409,97); use=FStar.Universe.PCM.fst(44,6-44,12)
                   (and
                    ;; def=FStar.Universe.PCM.fst(44,13-44,130); use=FStar.Universe.PCM.fst(44,6-44,12)
                    (forall ((@x9 Term))
                     (! (implies
                       (and
                        (HasType @x9 @x0)
                        ;; def=FStar.Universe.PCM.fst(44,28-44,48); use=FStar.Universe.PCM.fst(44,6-44,12)
                        (Valid
                         ;; def=FStar.Universe.PCM.fst(44,28-44,48); use=FStar.Universe.PCM.fst(44,6-44,12)
                         (FStar.PCM.composable a @x0 @x1 @x3 @x9)))
                       ;; def=FStar.Universe.PCM.fst(44,53-44,129); use=FStar.Universe.PCM.fst(44,6-44,12)
                       (or
                        label_4
                        ;; def=FStar.Universe.PCM.fst(44,53-44,129); use=FStar.Universe.PCM.fst(44,6-44,12)
                        (Valid
                         ;; def=FStar.Universe.PCM.fst(44,53-44,129); use=FStar.Universe.PCM.fst(44,6-44,12)
                         (FStar.PCM.composable
                          (U_max a b)
                          (FStar.Universe.raise_t a b @x0)
                          (FStar.Universe.PCM.raise a b @x0 @x1)
                          (FStar.Universe.raise_val a b @x0 @x3)
                          (FStar.Universe.raise_val a b @x0 @x9)))))
                      :qid @query.7))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.Universe.PCM.fst(44,6-44,12)
                    (forall ((@x9 Term))
                     (! (implies
                       (and
                        (HasType @x9 Prims.unit)
                        ;; def=FStar.Universe.PCM.fst(44,13-44,130); use=FStar.Universe.PCM.fst(44,6-44,12)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType @x10 @x0)
                            ;; def=FStar.Universe.PCM.fst(44,28-44,48); use=FStar.Universe.PCM.fst(44,6-44,12)
                            (Valid
                             ;; def=FStar.Universe.PCM.fst(44,28-44,48); use=FStar.Universe.PCM.fst(44,6-44,12)
                             (FStar.PCM.composable a @x0 @x1 @x3 @x10)))
                           ;; def=FStar.Universe.PCM.fst(44,53-44,129); use=FStar.Universe.PCM.fst(44,6-44,12)
                           (Valid
                            ;; def=FStar.Universe.PCM.fst(44,53-44,129); use=FStar.Universe.PCM.fst(44,6-44,12)
                            (FStar.PCM.composable
                             (U_max a b)
                             (FStar.Universe.raise_t a b @x0)
                             (FStar.Universe.PCM.raise a b @x0 @x1)
                             (FStar.Universe.raise_val a b @x0 @x3)
                             (FStar.Universe.raise_val a b @x0 @x10))))
                          :qid @query.9)))
                       ;; def=Prims.fst(409,29-409,97); use=FStar.Universe.PCM.fst(45,6-45,12)
                       (and
                        ;; def=FStar.Universe.PCM.fst(45,13-45,126); use=FStar.Universe.PCM.fst(45,6-45,12)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType @x10 (FStar.Universe.raise_t a b @x0))
                            ;; def=FStar.Universe.PCM.fst(45,28-45,84); use=FStar.Universe.PCM.fst(45,6-45,12)
                            (Valid
                             ;; def=FStar.Universe.PCM.fst(45,28-45,84); use=FStar.Universe.PCM.fst(45,6-45,12)
                             (FStar.PCM.composable
                              (U_max a b)
                              (FStar.Universe.raise_t a b @x0)
                              (FStar.Universe.PCM.raise a b @x0 @x1)
                              (FStar.Universe.raise_val a b @x0 @x2)
                              @x10)))
                           ;; def=FStar.Universe.PCM.fst(45,89-45,125); use=FStar.Universe.PCM.fst(45,6-45,12)
                           (or
                            label_5
                            ;; def=FStar.Universe.PCM.fst(45,89-45,125); use=FStar.Universe.PCM.fst(45,6-45,12)
                            (Valid
                             ;; def=FStar.Universe.PCM.fst(45,89-45,125); use=FStar.Universe.PCM.fst(45,6-45,12)
                             (FStar.PCM.composable
                              a
                              @x0
                              @x1
                              @x2
                              (FStar.Universe.downgrade_val a b @x0 @x10)))))
                          :qid @query.10))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.Universe.PCM.fst(45,6-45,12)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType @x10 Prims.unit)
                            ;; def=FStar.Universe.PCM.fst(45,13-45,126); use=FStar.Universe.PCM.fst(45,6-45,12)
                            (forall ((@x11 Term))
                             (! (implies
                               (and
                                (HasType @x11 (FStar.Universe.raise_t a b @x0))
                                ;; def=FStar.Universe.PCM.fst(45,28-45,84); use=FStar.Universe.PCM.fst(45,6-45,12)
                                (Valid
                                 ;; def=FStar.Universe.PCM.fst(45,28-45,84); use=FStar.Universe.PCM.fst(45,6-45,12)
                                 (FStar.PCM.composable
                                  (U_max a b)
                                  (FStar.Universe.raise_t a b @x0)
                                  (FStar.Universe.PCM.raise a b @x0 @x1)
                                  (FStar.Universe.raise_val a b @x0 @x2)
                                  @x11)))
                               ;; def=FStar.Universe.PCM.fst(45,89-45,125); use=FStar.Universe.PCM.fst(45,6-45,12)
                               (Valid
                                ;; def=FStar.Universe.PCM.fst(45,89-45,125); use=FStar.Universe.PCM.fst(45,6-45,12)
                                (FStar.PCM.composable
                                 a
                                 @x0
                                 @x1
                                 @x2
                                 (FStar.Universe.downgrade_val a b @x0 @x11))))
                              :qid @query.12)))
                           ;; def=FStar.PCM.fst(159,4-163,53); use=FStar.Universe.PCM.fst(46,6-46,11)
                           (and
                            ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.Universe.PCM.fst(46,6-46,11)
                            (or
                             label_6
                             ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.Universe.PCM.fst(46,6-46,11)
                             (Valid
                              ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.Universe.PCM.fst(46,6-46,11)
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (FStar.PCM.__proj__Mkpcm__item__refine@tok (U_max a b))
                                 (FStar.Universe.raise_t a b @x0))
                                (FStar.Universe.PCM.raise a b @x0 @x1))
                               @x8)))
                            ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.Universe.PCM.fst(46,6-46,11)
                            (or
                             label_7
                             ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.Universe.PCM.fst(46,6-46,11)
                             (Valid
                              ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.Universe.PCM.fst(46,6-46,11)
                              (FStar.PCM.compatible
                               (U_max a b)
                               (FStar.Universe.raise_t a b @x0)
                               (FStar.Universe.PCM.raise a b @x0 @x1)
                               (FStar.Universe.raise_val a b @x0 @x3)
                               @x8)))
                            ;; def=FStar.PCM.fst(161,4-163,53); use=FStar.Universe.PCM.fst(46,6-46,11)
                            (forall ((@x11 Term))
                             (! (implies
                               (HasType
                                @x11
                                (Tm_refine_1312f62af5c75853074dace230310901 a b @x0 @x1 @x2))
                               ;; def=FStar.PCM.fst(162,7-163,52); use=FStar.Universe.PCM.fst(46,6-46,11)
                               (and
                                ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.Universe.PCM.fst(46,6-46,11)
                                (or
                                 label_8
                                 ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.Universe.PCM.fst(46,6-46,11)
                                 (Valid
                                  ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.Universe.PCM.fst(46,6-46,11)
                                  (FStar.PCM.composable
                                   (U_max a b)
                                   (FStar.Universe.raise_t a b @x0)
                                   (FStar.Universe.PCM.raise a b @x0 @x1)
                                   (FStar.Universe.raise_val a b @x0 @x3)
                                   @x11)))
                                (implies
                                 ;; def=FStar.PCM.fst(163,8-163,25); use=FStar.Universe.PCM.fst(46,6-46,11)
                                 (=
                                  (FStar.PCM.op
                                   (U_max a b)
                                   (FStar.Universe.raise_t a b @x0)
                                   (FStar.Universe.PCM.raise a b @x0 @x1)
                                   (FStar.Universe.raise_val a b @x0 @x2)
                                   @x11)
                                  @x5)
                                 ;; def=FStar.PCM.fst(163,30-163,51); use=FStar.Universe.PCM.fst(46,6-46,11)
                                 (or
                                  label_9
                                  ;; def=FStar.PCM.fst(163,30-163,51); use=FStar.Universe.PCM.fst(46,6-46,11)
                                  (=
                                   (FStar.PCM.op
                                    (U_max a b)
                                    (FStar.Universe.raise_t a b @x0)
                                    (FStar.Universe.PCM.raise a b @x0 @x1)
                                    (FStar.Universe.raise_val a b @x0 @x3)
                                    @x11)
                                   @x8)))))
                              :pattern
                               ((FStar.PCM.composable
                                 (U_max a b)
                                 (FStar.Universe.raise_t a b @x0)
                                 (FStar.Universe.PCM.raise a b @x0 @x1)
                                 (FStar.Universe.raise_val a b @x0 @x2)
                                 @x11))
                              :qid @query.13))))
                          :qid @query.11))))
                      :qid @query.8))))
                  :qid @query.6)))
               :qid @query.5)))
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

; QUERY ID: (FStar.Universe.PCM.raise_frame_preserving_upd, 1)
; STATUS: unsat
